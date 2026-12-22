import NixLean.Proofs.Reuse
import NixLean.Semantics.Sweep

/-! The bottom-up phase leaves only right answers without doubt. It may stop
    early, and it may work on values that the new version never demands. -/
namespace NixLean.Reuse

variable {A W V : Type} [DecidableEq A] [DecidableEq W] [DecidableEq V]
variable {p q : Program A W V} {place : A → Nat}

/-- What must hold while the addresses in `rest` are still to be visited.
    Agreement of a result with its reads is not enough. The reads must come
    earlier, or a cycle could agree with itself and mean nothing. -/
structure Sweep.Sound (p : Program A W V) (place : A → Nat) (s : Sweep A W V) (rest : List A) : Prop where
  honest : ∀ a e, s.saved a = some e → e.Honest p.run
  work : ∀ a e, s.saved a = some e → s.doubt a = false → e.work = p.work a
  reads : ∀ a e, s.saved a = some e → s.doubt a = false → ∀ r ∈ e.reads,
    place r.1 < place a ∧ (∃ e', s.saved r.1 = some e' ∧ e'.value = r.2) ∧
      (s.doubt r.1 = true → r.1 ∈ rest)
  visited : ∀ a e, s.saved a = some e → s.doubt a = false → a ∉ rest → ∀ b ∈ rest, place a ≤ place b

omit [DecidableEq W] [DecidableEq V] in
/-- Results below everything unvisited are right. -/
theorem Sweep.Sound.means {s : Sweep A W V} {rest : List A} (h : s.Sound p place rest) :
    ∀ a e, s.saved a = some e → s.doubt a = false → (∀ b ∈ rest, place a ≤ place b) →
      p.Means a e.value := by
  intro a
  induction hn : place a using Nat.strongRecOn generalizing a with
  | _ n ih =>
    intro e he clear low
    subst hn
    refine ⟨e.reads, ?_⟩
    rw [← h.work a e he clear]
    refine fresh_of_replay (h.honest a e he) fun r hr => ?_
    obtain ⟨before, ⟨e', he', hv⟩, waits⟩ := h.reads a e he clear r hr
    have settled : s.doubt r.1 = false := by
      cases d : s.doubt r.1 with
      | false => rfl
      | true => have := low _ (waits d); omega
    rw [← hv]
    exact ih _ before r.1 rfl e' he' settled fun b hb => by have := low b hb; omega

omit [DecidableEq W] [DecidableEq V] in
/-- Results above unvisited ones are right as well if nothing below them is in
    doubt. `clean` is what a search from such a result down to settled ones
    went through. -/
theorem Sweep.Sound.ahead {s : Sweep A W V} {rest : List A} (h : s.Sound p place rest)
    {clean : A → Prop} (sure : ∀ a, clean a → s.doubt a = false)
    (closed : ∀ a e, clean a → s.saved a = some e → ∀ r ∈ e.reads,
      clean r.1 ∨ (s.doubt r.1 = false ∧ ∀ b ∈ rest, place r.1 ≤ place b)) :
    ∀ a e, clean a → s.saved a = some e → p.Means a e.value := by
  intro a
  induction hn : place a using Nat.strongRecOn generalizing a with
  | _ n ih =>
    intro e in_ he
    subst hn
    refine ⟨e.reads, ?_⟩
    rw [← h.work a e he (sure a in_)]
    refine fresh_of_replay (h.honest a e he) fun r hr => ?_
    obtain ⟨before, ⟨e', he', hv⟩, _⟩ := h.reads a e he (sure a in_) r hr
    rw [← hv]
    rcases closed a e in_ he r hr with more | ⟨clear, low⟩
    · exact ih _ before r.1 rfl e' more he'
    · exact h.means r.1 e' he' clear low
omit [DecidableEq A] [DecidableEq W] [DecidableEq V] in
/-- A run on right answers is a fresh run, and its reads were all known. -/
private theorem follow_fresh {known : A → Option V} (right : ∀ a v, known a = some v → p.Means a v)
    {n : Nat} {c : Code A V} {v : V} {t : Reads A V} (h : follow known n c = some (v, t)) :
    Fresh p c t v ∧ ∀ r ∈ t, known r.1 = some r.2 := by
  induction n generalizing c v t with
  | zero => cases c <;> simp [follow] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.done, by simp⟩
  | succ n ih =>
    cases c with
    | done => simp [follow] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.done, by simp⟩
    | read a next =>
      simp only [follow, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨x, hx, r, t', hr, rfl, rfl⟩ := h
      obtain ⟨_, m⟩ := right a x hx
      obtain ⟨f, all⟩ := ih hr
      refine ⟨.read m f, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hx
      · exact all r hr

omit [DecidableEq A] [DecidableEq W] [DecidableEq V] in
private theorem known_some {s : Sweep A W V} {a b : A} {v : V} (h : s.known place a b = some v) :
    s.doubt b = false ∧ place b < place a ∧ ∃ e, s.saved b = some e ∧ e.value = v := by
  unfold Sweep.known at h
  split at h
  · rename_i ok
    simp only [Option.map_eq_some_iff] at h
    exact ⟨ok.1, ok.2, h⟩
  · cases h

omit [DecidableEq W] [DecidableEq V] in
private theorem mark_clear {s : Sweep A W V} {a b : A} (h : (s.markReaders a).doubt b = false) :
    s.doubt b = false ∧ ∀ e, s.saved b = some e → ∀ r ∈ e.reads, r.1 ≠ a := by
  simp only [Sweep.markReaders, Bool.or_eq_false_iff] at h
  refine ⟨h.1, fun e he r hr same => ?_⟩
  have h := h.2
  simp only [he, List.any_eq_false] at h
  exact h r hr (by simp [same])

omit [DecidableEq W] [DecidableEq V] in
/-- Readers of the head that lose their footing are still to be visited. -/
private theorem Sweep.Sound.later {s : Sweep A W V} {a : A} {rest : List A}
    (h : s.Sound p place (a :: rest)) {b : A} {e : Entry A W V} (he : s.saved b = some e)
    (clear : s.doubt b = false) (after : place a < place b) : b ∈ rest := by
  by_cases member : b ∈ a :: rest
  · rcases List.mem_cons.mp member with rfl | hb
    · omega
    · exact hb
  · have := h.visited b e he clear member a (by simp); omega

omit [DecidableEq W] [DecidableEq V] in
/-- Leave the head behind. Either it is settled, or all its readers doubt. -/
private theorem Sweep.Sound.defer {s : Sweep A W V} {a : A} {rest : List A}
    (h : s.Sound p place (a :: rest)) (sorted : ∀ b ∈ rest, place a ≤ place b) :
    (s.markReaders a).Sound p place rest where
  honest := h.honest
  work b e he clear := h.work b e he (mark_clear clear).1
  reads b e he clear r hr := by
    obtain ⟨clear, others⟩ := mark_clear clear
    obtain ⟨before, value, waits⟩ := h.reads b e he clear r hr
    refine ⟨before, value, fun doubt => ?_⟩
    cases d : s.doubt r.1 with
    | true => exact (List.mem_cons.mp (waits d)).resolve_left (others e he r hr)
    | false =>
      -- The read was fine and only now came in doubt, so it follows the head.
      obtain ⟨e', he', _⟩ := value
      simp only [Sweep.markReaders, d, he', Bool.false_or, List.any_eq_true, decide_eq_true_eq] at doubt
      obtain ⟨x, hx, same⟩ := doubt
      have := (h.reads r.1 e' he' d x hx).1
      exact h.later he' d (by rw [same] at this; exact this)
  visited b e he clear out c hc := by
    have clear := (mark_clear clear).1
    by_cases same : b = a
    · subst same; exact sorted c hc
    · exact h.visited b e he clear (by simp [same, out]) c (by simp [hc])

omit [DecidableEq W] [DecidableEq V] in
/-- Settle the head with a result that its known reads support. -/
private theorem Sweep.Sound.settle {s : Sweep A W V} {a : A} {rest : List A} {e : Entry A W V}
    (h : s.Sound p place (a :: rest)) (sorted : ∀ b ∈ rest, place a ≤ place b)
    (honest : e.Honest p.run) (work : e.work = p.work a)
    (known : ∀ r ∈ e.reads, s.known place a r.1 = some r.2) :
    (∀ b e', (s.settle a e).saved b = some e' → (s.settle a e).doubt b = false → b ≠ a →
      (∀ r ∈ e'.reads, r.1 = a → e.value = r.2)) → (s.settle a e).Sound p place rest := by
  intro agree
  have old : ∀ {b e'}, b ≠ a → (s.settle a e).saved b = some e' → s.saved b = some e' := by
    intro b e' ne hb; simpa [Sweep.settle, ne] using hb
  have clean : ∀ {b}, b ≠ a → (s.settle a e).doubt b = false → s.doubt b = false := by
    intro b ne hb; simpa [Sweep.settle, ne] using hb
  constructor
  · intro b e' hb
    by_cases same : b = a
    · subst same; simp [Sweep.settle] at hb; subst hb; exact honest
    · exact h.honest b e' (old same hb)
  · intro b e' hb clear
    by_cases same : b = a
    · subst same; simp [Sweep.settle] at hb; subst hb; exact work
    · exact h.work b e' (old same hb) (clean same clear)
  · intro b e' hb clear r hr
    by_cases same : b = a
    · subst same
      simp [Sweep.settle] at hb; subst hb
      obtain ⟨d, before, e'', he'', hv⟩ := known_some (known r hr)
      have ne : r.1 ≠ b := fun x => by rw [x] at before; omega
      exact ⟨before, ⟨e'', by simp [Sweep.settle, ne, he''], hv⟩, by simp [Sweep.settle, ne, d]⟩
    · obtain ⟨before, ⟨e'', he'', hv⟩, waits⟩ := h.reads b e' (old same hb) (clean same clear) r hr
      by_cases head : r.1 = a
      · refine ⟨before, ⟨e, by simp [Sweep.settle, head], agree b e' hb clear same r hr head⟩, ?_⟩
        simp [Sweep.settle, head]
      · refine ⟨before, ⟨e'', by simp [Sweep.settle, head, he''], hv⟩, fun d => ?_⟩
        have d : s.doubt r.1 = true := by simpa [Sweep.settle, head] using d
        exact (List.mem_cons.mp (waits d)).resolve_left head
  · intro b e' hb clear out c hc
    by_cases same : b = a
    · subst same; exact sorted c hc
    · exact h.visited b e' (old same hb) (clean same clear) (by simp [same, out]) c (by simp [hc])

omit [DecidableEq W] [DecidableEq V] in
/-- The readers of a changed result come in doubt. -/
private theorem Sweep.Sound.change {s : Sweep A W V} {a : A} {rest : List A} {e : Entry A W V}
    (h : s.Sound p place (a :: rest)) (sorted : ∀ b ∈ rest, place a ≤ place b)
    (honest : e.Honest p.run) (work : e.work = p.work a)
    (known : ∀ r ∈ e.reads, s.known place a r.1 = some r.2) :
    ((s.settle a e).markReaders a).Sound p place rest := by
  have later := h.defer sorted
  have marked : (s.markReaders a).Sound p place (a :: rest) :=
    { later with
      reads := fun b e he clear r hr =>
        let ⟨x, y, z⟩ := later.reads b e he clear r hr
        ⟨x, y, fun d => List.mem_cons_of_mem _ (z d)⟩
      visited := fun b e he clear => h.visited b e he (mark_clear clear).1 }
  have still : ∀ r ∈ e.reads, (s.markReaders a).known place a r.1 = some r.2 := by
    intro r hr
    obtain ⟨d, before, e', he', hv⟩ := known_some (known r hr)
    have clear : (s.markReaders a).doubt r.1 = false := by
      simp only [Sweep.markReaders, d, he', Bool.false_or, List.any_eq_false, decide_eq_true_eq]
      intro x hx same
      have := (h.reads r.1 e' he' d x hx).1
      rw [same] at this; omega
    simp only [Sweep.known, clear, before, and_self, ↓reduceIte]
    simp [Sweep.markReaders, he', hv]
  have swap : (s.settle a e).markReaders a = (s.markReaders a).settle a e := by
    simp only [Sweep.markReaders, Sweep.settle, Sweep.mk.injEq, true_and]
    funext b
    by_cases same : b = a
    · subst same
      simp only [↓reduceIte, Bool.false_or, List.any_eq_false, decide_eq_true_eq]
      intro r hr eq
      have := (known_some (known r hr)).2.1
      rw [eq] at this; omega
    · simp [same]
  rw [swap]
  refine marked.settle sorted honest work still fun b e' hb clear ne r hr head => ?_
  have hb : s.saved b = some e' := by simpa [Sweep.settle, Sweep.markReaders, ne] using hb
  have clear : (s.markReaders a).doubt b = false := by simpa [Sweep.settle, ne] using clear
  exact absurd head ((mark_clear clear).2 e' hb r hr)

theorem Sweep.Sound.step {s : Sweep A W V} {a : A} {rest : List A} {fuel : Nat}
    (h : s.Sound p place (a :: rest)) (sorted : ∀ b ∈ rest, place a ≤ place b) :
    (s.step p place fuel a).Sound p place rest := by
  -- Known answers are right, because everything before the head is settled.
  have right : ∀ b v, s.known place a b = some v → p.Means b v := by
    intro b v hb
    obtain ⟨d, before, e, he, hv⟩ := known_some hb
    rw [← hv]
    refine h.means b e he d fun c hc => ?_
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := sorted c hc; omega
  unfold Sweep.step
  split
  · split
    · -- Nothing is saved here, so nobody without doubt reads it.
      rename_i d none
      refine ⟨h.honest, h.work, fun b e he clear r hr => ?_, fun b e he clear out c hc => ?_⟩
      · obtain ⟨before, ⟨e', he', hv⟩, waits⟩ := h.reads b e he clear r hr
        refine ⟨before, ⟨e', he', hv⟩, fun d' => (List.mem_cons.mp (waits d')).resolve_left ?_⟩
        intro same; rw [same, none] at he'; cases he'
      · by_cases same : b = a
        · subst same; rw [none] at he; cases he
        · exact h.visited b e he clear (by simp [same, out]) c (by simp [hc])
    · rename_i e he
      split
      · rename_i ok
        refine h.settle sorted (h.honest a e he) ok.1 ok.2 fun b e' hb clear ne r hr head => ?_
        have hb : s.saved b = some e' := by simpa [Sweep.settle, ne] using hb
        have clear : s.doubt b = false := by simpa [Sweep.settle, ne] using clear
        obtain ⟨_, ⟨x, hx, hv⟩, _⟩ := h.reads b e' hb clear r hr
        rw [head, he] at hx; cases hx; exact hv
      · split
        · exact h.defer sorted
        · rename_i v t run
          obtain ⟨fresh, known⟩ := follow_fresh right run
          split
          · rename_i same
            refine h.settle sorted fresh.replay rfl known fun b e' hb clear ne r hr head => ?_
            have hb : s.saved b = some e' := by simpa [Sweep.settle, ne] using hb
            have clear : s.doubt b = false := by simpa [Sweep.settle, ne] using clear
            obtain ⟨_, ⟨x, hx, hv⟩, _⟩ := h.reads b e' hb clear r hr
            rw [head, he] at hx; cases hx; exact same.trans hv
          · exact h.change sorted fresh.replay rfl known
  · rename_i d
    refine ⟨h.honest, h.work, fun b e he clear r hr => ?_, fun b e he clear out c hc => ?_⟩
    · obtain ⟨before, value, waits⟩ := h.reads b e he clear r hr
      refine ⟨before, value, fun d' => (List.mem_cons.mp (waits d')).resolve_left ?_⟩
      intro same; rw [same] at d'; exact d d'
    · by_cases same : b = a
      · subst same; exact sorted c hc
      · exact h.visited b e he clear (by simp [same, out]) c (by simp [hc])

/-- The whole phase, or any part of it. -/
theorem Sweep.Sound.run {s : Sweep A W V} {order rest : List A} {fuel : Nat}
    (h : s.Sound p place (order ++ rest))
    (sorted : (order ++ rest).Pairwise fun a b => place a ≤ place b) :
    (s.run p place fuel order).Sound p place rest := by
  induction order generalizing s with
  | nil => exact h
  | cons a order ih =>
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp sorted
    exact ih (h.step first) sorted

omit [DecidableEq W] [DecidableEq V] in
/-- To stop early, put all readers of doubtful results in doubt as well. More
    doubt never hurts. -/
theorem Sweep.Sound.stop {s t : Sweep A W V} {rest : List A} (h : s.Sound p place rest)
    (saved : t.saved = s.saved) (more : ∀ a, s.doubt a = true → t.doubt a = true)
    (closed : ∀ a e, t.saved a = some e → t.doubt a = false → ∀ r ∈ e.reads, t.doubt r.1 = false) :
    t.Sound p place [] := by
  have clear : ∀ {a}, t.doubt a = false → s.doubt a = false := by
    intro a ha
    cases d : s.doubt a with
    | false => rfl
    | true => rw [more a d] at ha; cases ha
  refine ⟨?_, ?_, ?_, by simp⟩
  · rw [saved]; exact h.honest
  · intro a e he d; rw [saved] at he; exact h.work a e he (clear d)
  · intro a e he d r hr
    have hc := closed a e he d r hr
    rw [saved] at he ⊢
    obtain ⟨before, value, _⟩ := h.reads a e he (clear d) r hr
    exact ⟨before, value, by simp [hc]⟩

omit [DecidableEq W] [DecidableEq V] in
/-- Afterwards the top-down phase can take over. -/
theorem Sweep.Sound.store {s : Sweep A W V} (h : s.Sound p place []) : s.store.Valid p where
  honest := h.honest
  current a v hv := by
    simp only [Sweep.store] at hv
    split at hv
    · cases hv
    · rename_i d
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact h.means a e he (by simpa using d) (by simp)

/-! ## From one version to the next -/

/-- Every current value was saved with reads that are current themselves. -/
def Store.Linked (p : Program A W V) (s : Store A W V) : Prop :=
  ∀ a v, s.current a = some v → ∃ e, s.saved a = some e ∧ e.work = p.work a ∧ e.value = v ∧
    ∀ r ∈ e.reads, s.current r.1 = some r.2

/-- What a demand leaves behind: current values stay, and all are linked. -/
private structure Grows (p : Program A W V) (s s' : Store A W V) : Prop where
  linked : s'.Linked p
  keeps : ∀ a v, s.current a = some v → s'.current a = some v

omit [DecidableEq W] [DecidableEq V] in
private theorem Grows.finish {s : Store A W V} {a : A} {e : Entry A W V} (valid : s.Valid p)
    (linked : s.Linked p) (work : e.work = p.work a) (means : p.Means a e.value)
    (reads : ∀ r ∈ e.reads, s.current r.1 = some r.2) : Grows p s (s.finish a e) := by
  have keeps : ∀ b v, s.current b = some v → (s.finish a e).current b = some v := by
    intro b v hv
    simp only [Store.finish]
    split
    · rename_i same; subst same; rw [(valid.current b v hv).unique means]
    · exact hv
  refine ⟨fun b v hv => ?_, keeps⟩
  by_cases same : b = a
  · subst same
    simp only [Store.finish, ↓reduceIte, Option.some.injEq] at hv
    exact ⟨e, by simp [Store.finish], work, hv, fun r hr => keeps _ _ (reads r hr)⟩
  · have hv : s.current b = some v := by simpa [Store.finish, same] using hv
    obtain ⟨x, hx, w, y, all⟩ := linked b v hv
    exact ⟨x, by simpa [Store.finish, same] using hx, w, y, fun r hr => keeps _ _ (all r hr)⟩

private def Links (p : Program A W V) (d : Store A W V → A → Option (V × Store A W V)) : Prop :=
  ∀ s a v s', s.Valid p → s.Linked p → d s a = some (v, s') →
    s'.Valid p ∧ Grows p s s' ∧ s'.current a = some v

omit [DecidableEq W] in
private theorem check_links {d} (hd : Links p d) {t : Reads A V} {s s' : Store A W V} {b : Bool}
    (hs : s.Valid p) (hl : s.Linked p) (h : check d s t = some (b, s')) :
    s'.Valid p ∧ Grows p s s' ∧ (b = true → ∀ r ∈ t, s'.current r.1 = some r.2) := by
  induction t generalizing s with
  | nil =>
    simp only [check, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
    exact ⟨hs, ⟨hl, fun _ _ x => x⟩, by simp⟩
  | cons r rest ih =>
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨v, s₁, hv, h⟩ := h
    obtain ⟨hs₁, g₁, c₁⟩ := hd _ _ _ _ hs hl hv
    split at h
    · rename_i same
      obtain ⟨hs', g, all⟩ := ih hs₁ g₁.linked h
      refine ⟨hs', ⟨g.linked, fun a v x => g.keeps _ _ (g₁.keeps _ _ x)⟩, fun hb x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [← same]; exact g.keeps _ _ c₁
      · exact all hb x hx
    · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs₁, g₁, by simp⟩

omit [DecidableEq W] [DecidableEq V] in
private theorem execute_links {d} (hd : Links p d) {n : Nat} {c : Code A V} {s s' : Store A W V}
    {v : V} {t : Reads A V} (hs : s.Valid p) (hl : s.Linked p) (h : execute d n s c = some (v, t, s')) :
    s'.Valid p ∧ Grows p s s' ∧ ∀ r ∈ t, s'.current r.1 = some r.2 := by
  induction n generalizing c s v t with
  | zero =>
    cases c <;> simp [execute] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨hs, ⟨hl, fun _ _ x => x⟩, by simp⟩
  | succ n ih =>
    cases c with
    | done => simp [execute] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨hs, ⟨hl, fun _ _ x => x⟩, by simp⟩
    | read a next =>
      simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨x, s₁, hx, r, t', s₂, hr, rfl, rfl, rfl⟩ := h
      obtain ⟨hs₁, g₁, c₁⟩ := hd _ _ _ _ hs hl hx
      obtain ⟨hs₂, g, all⟩ := ih hs₁ g₁.linked hr
      refine ⟨hs₂, ⟨g.linked, fun a v x => g.keeps _ _ (g₁.keeps _ _ x)⟩, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact g.keeps _ _ c₁
      · exact all y hy

theorem demand_links (n : Nat) : Links p (demand p n) := by
  induction n with
  | zero => intro s a v s' _ _ h; simp [demand] at h
  | succ n ih =>
    intro s a v s' hs hl h
    have means := (demand_good (n + 1) _ _ _ _ hs h).1
    have valid := (demand_good (n + 1) _ _ _ _ hs h).2
    refine ⟨valid, ?_⟩
    have rerun : ∀ {u : Store A W V}, u.Valid p → Grows p s u →
        ((execute (demand p n) n u (p.run (p.work a))).bind fun x =>
          some (x.1, x.2.2.finish a ⟨p.work a, x.2.1, x.1⟩)) = some (v, s') →
        Grows p s s' ∧ s'.current a = some v := by
      intro u hu gu h
      simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨r, t, s₁, hr, rfl, rfl⟩ := h
      obtain ⟨hs₁, g₁, all⟩ := execute_links ih hu gu.linked hr
      have g := Grows.finish (e := ⟨p.work a, t, r⟩) hs₁ g₁.linked rfl means all
      exact ⟨⟨g.linked, fun b w x => g.keeps _ _ (g₁.keeps _ _ (gu.keeps _ _ x))⟩, by simp [Store.finish]⟩
    have same : Grows p s s := ⟨hl, fun _ _ x => x⟩
    simp only [demand] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨same, hx⟩
    · split at h
      · exact rerun hs same h
      · rename_i e he
        split at h
        · rename_i work
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨b, s₁, hc, h⟩ := h
          obtain ⟨hs₁, g₁, all⟩ := check_links ih hs hl hc
          split at h
          · rename_i ok
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have g := Grows.finish hs₁ g₁.linked work means (all ok)
            exact ⟨⟨g.linked, fun b w x => g.keeps _ _ (g₁.keeps _ _ x)⟩, by simp [Store.finish]⟩
          · exact rerun hs₁ g₁ h
        · exact rerun hs same h

omit [DecidableEq V] in
/-- A finished answer and any edit give a sound start for the next version.
    `order` lists the current addresses, reads before readers. -/
theorem Store.Linked.edit {s : Store A W V} (h : s.Linked p) (valid : s.Valid p) (same : p.run = q.run)
    {order : List A} (all : ∀ a v, s.current a = some v → a ∈ order)
    (before : ∀ a e, s.saved a = some e → (s.current a).isSome → ∀ r ∈ e.reads, place r.1 < place a) :
    (s.edit q).Sound q place order := by
  have clear : ∀ a e, s.saved a = some e → (s.edit q).doubt a = false →
      ∃ v, s.current a = some v ∧ e.work = q.work a := by
    intro a e he d
    simp only [Store.edit, he] at d
    split at d
    · rename_i x v hx hv; cases hx; exact ⟨v, hv, by simpa using d⟩
    · cases d
  constructor
  · intro a e he; rw [← same]; exact valid.honest a e he
  · intro a e he d; exact (clear a e he d).choose_spec.2
  · intro a e he d r hr
    obtain ⟨v, hv, _⟩ := clear a e he d
    obtain ⟨e', he', _, _, reads⟩ := h a v hv
    have he : s.saved a = some e := he
    rw [he] at he'; cases he'
    have current := reads r hr
    obtain ⟨x, hx, _, hv', _⟩ := h r.1 r.2 current
    exact ⟨before a e he (by simp [hv]) r hr, ⟨x, hx, hv'⟩, fun _ => all _ _ current⟩
  · intro a e he d out
    obtain ⟨v, hv, _⟩ := clear a e he d
    exact absurd (all a v hv) out

omit [DecidableEq W] [DecidableEq V] in
theorem Sweep.Sound.linked {s : Sweep A W V} (h : s.Sound p place []) : s.store.Linked p := by
  intro a v hv
  simp only [Sweep.store] at hv
  split at hv
  · cases hv
  · rename_i d
    have d : s.doubt a = false := by simpa using d
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
    refine ⟨e, he, h.work a e he d, rfl, fun r hr => ?_⟩
    obtain ⟨_, ⟨x, hx, hv⟩, waits⟩ := h.reads a e he d r hr
    have clear : s.doubt r.1 = false := by
      cases c : s.doubt r.1 with
      | false => rfl
      | true => exact absurd (waits c) (by simp)
    simp [Sweep.store, clear, hx, hv]

/-! ## A suitable order exists -/

/-- The value at an address needs reads nested at most this deep. -/
private inductive Within (p : Program A W V) : Nat → A → Prop where
  | mk : Fresh p (p.run (p.work a)) t v → (∀ r ∈ t, Within p n r.1) → Within p (n + 1) a

omit [DecidableEq A] [DecidableEq W] [DecidableEq V] in
private theorem Within.mono {n m : Nat} {a : A} (h : Within p n a) (le : n ≤ m) : Within p m a := by
  induction h generalizing m with
  | mk f _ ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .mk f fun r hr => ih r hr (by omega)

omit [DecidableEq A] [DecidableEq W] [DecidableEq V] in
private theorem within_of_fresh {c : Code A V} {t : Reads A V} {v : V} (f : Fresh p c t v) :
    ∃ n, ∀ r ∈ t, Within p n r.1 := by
  induction f with
  | done => exact ⟨0, by simp⟩
  | read f _ ih₁ ih₂ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₂
    refine ⟨max (n + 1) m, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (Within.mk f hn).mono (by omega)
    · exact (hm r hr).mono (by omega)

private theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases smaller : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := smaller; exact ih m lt hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_lt fun lt => smaller ⟨m, lt, hm⟩⟩

omit [DecidableEq W] [DecidableEq V] in
/-- Values that have a meaning are never read in a cycle. So the addresses of
    any finished version can be listed with reads before their readers. -/
theorem order_exists {s : Store A W V} (valid : s.Valid p) (linked : s.Linked p) (known : List A)
    (all : ∀ a v, s.current a = some v → a ∈ known) :
    ∃ (place : A → Nat) (order : List A), order.Pairwise (fun a b => place a ≤ place b) ∧
      (∀ a v, s.current a = some v → a ∈ order) ∧
      ∀ a e, s.saved a = some e → (s.current a).isSome → ∀ r ∈ e.reads, place r.1 < place a := by
  have choice : ∀ a, ∃ n, (∃ m, Within p m a) → Within p n a ∧ ∀ m, Within p m a → n ≤ m := by
    intro a
    by_cases h : ∃ m, Within p m a
    · obtain ⟨n, hn⟩ := least h; exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun x => absurd x h⟩
  let place a := (choice a).choose
  have spec : ∀ a, (∃ m, Within p m a) → Within p (place a) a ∧ ∀ m, Within p m a → place a ≤ m :=
    fun a => (choice a).choose_spec
  refine ⟨place, known.mergeSort (fun a b => decide (place a ≤ place b)), ?_, ?_, ?_⟩
  · refine (List.pairwise_mergeSort (le := fun a b => decide (place a ≤ place b)) ?_ ?_ known).imp
      fun h => by simpa using h
    · intro a b c; simp only [decide_eq_true_eq]; omega
    · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  · intro a v hv; exact List.mem_mergeSort.mpr (all a v hv)
  · intro a e he hc r hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨x, hx, work, _, reads⟩ := linked a v hv
    rw [he] at hx; cases hx
    obtain ⟨t, f⟩ := valid.current a v hv
    have g : Fresh p (p.run (p.work a)) e.reads e.value := by
      rw [← work]
      exact fresh_of_replay (valid.honest a e he) fun r hr => valid.current _ _ (reads r hr)
    obtain ⟨n, hn⟩ := within_of_fresh f
    have here := (spec a ⟨n + 1, .mk f hn⟩).1
    generalize place a = k at here ⊢
    cases here with
    | mk f' inner =>
      have inner := inner r (by rw [(f'.unique g).1]; exact hr)
      have := (spec r.1 ⟨_, inner⟩).2 _ inner
      omega

/-! ## A session -/

/-- What a finished version hands to the next one. -/
structure Store.Ready (p : Program A W V) (s : Store A W V) : Prop where
  valid : s.Valid p
  linked : s.Linked p

omit [DecidableEq A] [DecidableEq W] [DecidableEq V] in
theorem empty_ready [DecidableEq A] : Store.Ready p ⟨fun _ => none, fun _ => none⟩ :=
  ⟨⟨by simp, by simp⟩, by intro a v h; cases h⟩

/-- `t` is where the phase ended. Readers of doubtful results are in doubt. -/
structure Sweep.Ends (s t : Sweep A W V) : Prop where
  saved : t.saved = s.saved
  more : ∀ a, s.doubt a = true → t.doubt a = true
  closed : ∀ a e, t.saved a = some e → t.doubt a = false → ∀ r ∈ e.reads, t.doubt r.1 = false

omit [DecidableEq W] [DecidableEq V] in
/-- After visiting everything, nothing more has to be put in doubt. -/
theorem Sweep.Sound.ends {s : Sweep A W V} (h : s.Sound p place []) : s.Ends s where
  saved := rfl
  more _ d := d
  closed a e he d r hr := by
    cases c : s.doubt r.1 with
    | false => rfl
    | true => exact absurd ((h.reads a e he d r hr).2.2 c) (by simp)

private theorem prepared {s : Store A W V} {t : Sweep A W V} {first rest : List A} {fuel : Nat}
    (ready : s.Ready p) (same : p.run = q.run)
    (sorted : (first ++ rest).Pairwise fun a b => place a ≤ place b)
    (all : ∀ a v, s.current a = some v → a ∈ first ++ rest)
    (before : ∀ a e, s.saved a = some e → (s.current a).isSome → ∀ r ∈ e.reads, place r.1 < place a)
    (ends : ((s.edit q).run q place fuel first).Ends t) : t.Sound q place [] :=
  ((ready.linked.edit ready.valid same all before).run (fuel := fuel) sorted).stop
    ends.saved ends.more ends.closed

/-- Edit any work, settle the addresses in `first` bottom-up, then demand. The
    answer is the only answer of a fresh evaluation of the new version, and the
    store is ready for the next edit. The phase may stop anywhere, give up on
    any address and run work that the new version never demands. -/
theorem session_correct {s s' : Store A W V} {t : Sweep A W V} {first rest : List A}
    {fuel n : Nat} {a : A} {v : V} (ready : s.Ready p) (same : p.run = q.run)
    (sorted : (first ++ rest).Pairwise fun a b => place a ≤ place b)
    (all : ∀ a v, s.current a = some v → a ∈ first ++ rest)
    (before : ∀ a e, s.saved a = some e → (s.current a).isSome → ∀ r ∈ e.reads, place r.1 < place a)
    (ends : ((s.edit q).run q place fuel first).Ends t)
    (h : demand q n t.store a = some (v, s')) :
    (∀ v', q.Means a v' ↔ v' = v) ∧ s'.Ready q := by
  have done := prepared ready same sorted all before ends
  obtain ⟨m, valid⟩ := demand_good n _ _ _ _ done.store h
  obtain ⟨_, grows, _⟩ := demand_links n _ _ _ _ done.store done.linked h
  exact ⟨fun v' => ⟨fun m' => m'.unique m, fun e => e ▸ m⟩, valid, grows.linked⟩

/-- If a fresh evaluation finishes, the session answers. -/
theorem session_complete {s : Store A W V} {t : Sweep A W V} {first rest : List A}
    {fuel : Nat} {a : A} {v : V} (ready : s.Ready p) (same : p.run = q.run)
    (sorted : (first ++ rest).Pairwise fun a b => place a ≤ place b)
    (all : ∀ a v, s.current a = some v → a ∈ first ++ rest)
    (before : ∀ a e, s.saved a = some e → (s.current a).isSome → ∀ r ∈ e.reads, place r.1 < place a)
    (ends : ((s.edit q).run q place fuel first).Ends t) (means : q.Means a v) :
    ∃ N, ∀ n, N ≤ n → ∃ s', demand q n t.store a = some (v, s') := by
  obtain ⟨N, h⟩ := reuse_complete means
  exact ⟨N, fun n hn => h n hn _ (prepared ready same sorted all before ends).store⟩

end NixLean.Reuse
