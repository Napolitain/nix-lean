import NixLean.Semantics.Reuse

/-! The reuse algorithm returns exactly what evaluation from scratch returns.
    The saved results may come from any earlier version, or from none. -/
namespace NixLean.Reuse

variable {A W V : Type} {p : Program A W V}

/-- A version determines at most one answer and one list of reads. -/
theorem Fresh.unique {c : Code A V} {t t' : Reads A V} {v v' : V}
    (h : Fresh p c t v) (h' : Fresh p c t' v') : t = t' ∧ v = v' := by
  induction h generalizing t' v' with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | read _ _ ih₁ ih₂ =>
    cases h' with
    | read i r =>
      obtain ⟨_, rfl⟩ := ih₁ i
      obtain ⟨rfl, rfl⟩ := ih₂ r
      exact ⟨rfl, rfl⟩

theorem Program.Means.unique {a : A} {v v' : V} (h : p.Means a v) (h' : p.Means a v') : v = v' :=
  (h.choose_spec.unique h'.choose_spec).2

variable [DecidableEq A]

theorem Fresh.replay {c : Code A V} {t : Reads A V} {v : V} (h : Fresh p c t v) :
    replay c t = some v := by
  induction h with
  | done => rfl
  | read _ _ _ ih => simpa [Reuse.replay] using ih

/-- Recorded answers that still hold carry a result into the new version. -/
theorem fresh_of_replay {c : Code A V} {t : Reads A V} {v : V}
    (h : replay c t = some v) (reads : ∀ r ∈ t, p.Means r.1 r.2) : Fresh p c t v := by
  induction t generalizing c with
  | nil => cases c <;> simp_all [Reuse.replay]; exact .done
  | cons r rest ih =>
    cases c with
    | done => simp [Reuse.replay] at h
    | read a next =>
      simp only [Reuse.replay] at h
      split at h
      · rename_i same
        subst same
        obtain ⟨inner, hi⟩ := reads r (by simp)
        exact .read hi (ih h fun x hx => reads x (by simp [hx]))
      · cases h

variable [DecidableEq W] [DecidableEq V]

/-- Saved entries need only be honest. Current values must be right. -/
structure Store.Valid (p : Program A W V) (s : Store A W V) : Prop where
  honest : ∀ a e, s.saved a = some e → e.Honest p.run
  current : ∀ a v, s.current a = some v → p.Means a v

omit [DecidableEq W] [DecidableEq V] in
theorem Store.Valid.finish {s : Store A W V} (h : s.Valid p) {a : A} {e : Entry A W V}
    (honest : e.Honest p.run) (means : p.Means a e.value) : (s.finish a e).Valid p where
  honest b x hx := by
    simp only [Store.finish] at hx
    split at hx
    · cases hx; exact honest
    · exact h.honest b x hx
  current b v hv := by
    simp only [Store.finish] at hv
    split at hv
    · rename_i same; subst same; cases hv; exact means
    · exact h.current b v hv

private def Good (p : Program A W V) (d : Store A W V → A → Option (V × Store A W V)) : Prop :=
  ∀ s a v s', s.Valid p → d s a = some (v, s') → p.Means a v ∧ s'.Valid p

omit [DecidableEq W] in
private theorem check_good {d} (hd : Good p d) {t : Reads A V} {s s' : Store A W V} {b : Bool}
    (hs : s.Valid p) (h : check d s t = some (b, s')) :
    s'.Valid p ∧ (b = true → ∀ r ∈ t, p.Means r.1 r.2) := by
  induction t generalizing s with
  | nil => simp only [check, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp [hs]
  | cons r rest ih =>
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨v, s₁, hv, h⟩ := h
    obtain ⟨m, hs₁⟩ := hd _ _ _ _ hs hv
    split at h
    · rename_i same
      subst same
      obtain ⟨hs', ok⟩ := ih hs₁ h
      refine ⟨hs', fun hb x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact m
      · exact ok hb x hx
    · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs₁, by simp⟩

omit [DecidableEq W] [DecidableEq V] in
private theorem execute_good {d} (hd : Good p d) {n : Nat} {c : Code A V} {s s' : Store A W V}
    {v : V} {t : Reads A V} (hs : s.Valid p) (h : execute d n s c = some (v, t, s')) :
    Fresh p c t v ∧ s'.Valid p := by
  induction n generalizing c s v t with
  | zero => cases c <;> simp [execute] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨.done, hs⟩
  | succ n ih =>
    cases c with
    | done => simp [execute] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨.done, hs⟩
    | read a next =>
      simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨x, s₁, hx, r, t', s₂, hr, rfl, rfl, rfl⟩ := h
      obtain ⟨⟨_, m⟩, hs₁⟩ := hd _ _ _ _ hs hx
      obtain ⟨f, hs₂⟩ := ih hs₁ hr
      exact ⟨.read m f, hs₂⟩

theorem demand_good (n : Nat) : Good p (demand p n) := by
  induction n with
  | zero => intro s a v s' _ h; simp [demand] at h
  | succ n ih =>
    intro s a v s' hs h
    have rerun : ∀ {u : Store A W V}, u.Valid p →
        ((execute (demand p n) n u (p.run (p.work a))).bind fun x =>
          some (x.1, x.2.2.finish a ⟨p.work a, x.2.1, x.1⟩)) = some (v, s') →
        p.Means a v ∧ s'.Valid p := by
      intro u hu h
      simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨r, t, s₁, hr, rfl, rfl⟩ := h
      obtain ⟨f, hs₁⟩ := execute_good ih hu hr
      exact ⟨⟨t, f⟩, hs₁.finish f.replay ⟨t, f⟩⟩
    simp only [demand] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs.current a _ hx, hs⟩
    · split at h
      · exact rerun hs h
      · rename_i e he
        split at h
        · rename_i same
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨b, s₁, hc, h⟩ := h
          obtain ⟨hs₁, reads⟩ := check_good ih hs hc
          split at h
          · rename_i ok
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have honest := hs.honest a e he
            have f : Fresh p (p.run (p.work a)) e.reads e.value := by
              rw [← same]; exact fresh_of_replay honest (reads ok)
            exact ⟨⟨_, f⟩, hs₁.finish honest ⟨_, f⟩⟩
          · exact rerun hs₁ h
        · exact rerun hs h

/-- A new version starts by forgetting which values are current. -/
def Store.reopen (s : Store A W V) : Store A W V := { s with current := fun _ => none }

omit [DecidableEq W] [DecidableEq V] in
theorem Store.Valid.reopen {q : Program A W V} {s : Store A W V} (h : s.Valid p)
    (same : p.run = q.run) : s.reopen.Valid q where
  honest a e he := by rw [← same]; exact h.honest a e he
  current _ _ hv := by cases hv

/-- Whatever the previous version was and however the inputs changed, an
    answer obtained with reuse is the answer of a fresh evaluation, and the
    resulting store can serve the next version. -/
theorem reuse_correct {q : Program A W V} {s s' : Store A W V} {a : A} {v : V} {n : Nat}
    (previous : s.Valid p) (same : p.run = q.run) (h : demand q n s.reopen a = some (v, s')) :
    (∀ v', q.Means a v' ↔ v' = v) ∧ s'.Valid q := by
  obtain ⟨m, hs⟩ := demand_good n _ _ _ _ (previous.reopen same) h
  exact ⟨fun v' => ⟨fun m' => m'.unique m, fun e => e ▸ m⟩, hs⟩

/-- With enough fuel both ways of finishing a computation succeed: running
    it, and checking any honest list of recorded reads for the same work. -/
private def Settles (p : Program A W V) (c : Code A V) (t : Reads A V) (v : V) : Prop :=
  ∃ N, ∀ n m, N ≤ n → N ≤ m → ∀ s : Store A W V, s.Valid p →
    (∃ s', execute (demand p n) m s c = some (v, t, s')) ∧
    ∀ old r, replay c old = some r → ∃ b s', check (demand p n) s old = some (b, s')

private theorem demand_settles {a : A} {t : Reads A V} {v : V}
    (f : Fresh p (p.run (p.work a)) t v) (h : Settles p (p.run (p.work a)) t v) :
    ∃ N, ∀ n, N ≤ n → ∀ s : Store A W V, s.Valid p → ∃ s', demand p n s a = some (v, s') := by
  obtain ⟨N, h⟩ := h
  refine ⟨N + 1, fun n hn s hs => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn : N ≤ n := by omega
  suffices some : ∃ x, demand p (n + 1) s a = some x by
    obtain ⟨⟨v', s'⟩, hx⟩ := some
    have m := (demand_good (n + 1) _ _ _ _ hs hx).1
    exact ⟨s', by rw [hx, m.unique ⟨t, f⟩]⟩
  have run : ∀ u : Store A W V, u.Valid p → ∃ s', execute (demand p n) n u (p.run (p.work a)) = some (v, t, s') :=
    fun u hu => (h n n hn hn u hu).1
  simp only [demand]
  split
  · exact ⟨_, rfl⟩
  · split
    · obtain ⟨s', hr⟩ := run s hs
      simp [hr]
    · rename_i e he
      split
      · rename_i same
        have honest := hs.honest a e he
        rw [Entry.Honest, same] at honest
        obtain ⟨b, s₁, hc⟩ := (h n n hn hn s hs).2 _ _ honest
        obtain ⟨s', hr⟩ := run s₁ (check_good (demand_good n) hs hc).1
        cases b <;> simp [hc, hr]
      · obtain ⟨s', hr⟩ := run s hs
        simp [hr]

private theorem settles {c : Code A V} {t : Reads A V} {v : V} (h : Fresh p c t v) :
    Settles p c t v := by
  induction h with
  | done =>
    refine ⟨0, fun n m _ _ s _ => ⟨⟨s, by cases m <;> rfl⟩, fun old r ho => ?_⟩⟩
    cases old with
    | nil => exact ⟨true, s, rfl⟩
    | cons => simp [Reuse.replay] at ho
  | @read a inner v next rest r f _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := demand_settles f ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨max N₁ N₂ + 1, fun n m hn hm s hs => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨s₁, hd⟩ := h₁ n (by omega) s hs
    have hs₁ := (demand_good n _ _ _ _ hs hd).2
    obtain ⟨⟨s₂, he⟩, hc⟩ := h₂ n m (by omega) (by omega) s₁ hs₁
    refine ⟨⟨s₂, by simp [execute, hd, he]⟩, fun old x ho => ?_⟩
    cases old with
    | nil => exact ⟨true, s, rfl⟩
    | cons o old =>
      obtain ⟨b, w⟩ := o
      simp only [Reuse.replay] at ho
      split at ho
      · rename_i same
        subst same
        simp only [check, hd, Option.bind_eq_bind, Option.bind_some]
        split
        · rename_i eq
          subst eq
          exact hc _ _ ho
        · exact ⟨false, s₁, rfl⟩
      · cases ho

/-- Reuse never demands a value that a fresh evaluation would not. So if the
    fresh evaluation finishes, reuse finishes too, with the same answer. -/
theorem reuse_complete {a : A} {v : V} (h : p.Means a v) :
    ∃ N, ∀ n, N ≤ n → ∀ s : Store A W V, s.Valid p → ∃ s', demand p n s a = some (v, s') := by
  obtain ⟨_, f⟩ := h
  exact demand_settles f (settles f)

/-- If the program is the same and nothing is missing, no work is rerun: an
    entry whose reads all hold is returned as it was saved. -/
theorem reuse_hit {n : Nat} {s s' : Store A W V} {a : A} {e : Entry A W V}
    (absent : s.current a = none) (saved : s.saved a = some e) (work : e.work = p.work a)
    (reads : check (demand p n) s e.reads = some (true, s')) :
    demand p (n + 1) s a = some (e.value, s'.finish a e) := by
  simp [demand, absent, saved, work, reads]

end NixLean.Reuse
