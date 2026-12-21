import NixLean.Runtime.EvalState

/-! Equivalence to the evaluator's original transformer stack.
The comparison includes the final machine, host errors and IO token. -/
namespace NixLean.Runtime.EvalState
variable {ε σ α β : Type}

abbrev Prior (ε σ : Type) := ExceptT ε (StateT σ IO)

def prior (x : EvalState ε σ α) : Prior ε σ α := ExceptT.mk x.run

def ofRun (x : StateT σ IO (Except ε α)) : EvalState ε σ α :=
  fun s w => match x.run s w with
    | .ok (.ok a, t) w' => .ok a t w'
    | .ok (.error e, t) w' => .error e t w'
    | .error e w' => .ioError e w'

def ofPrior (x : Prior ε σ α) : EvalState ε σ α := ofRun x.run

theorem run_world (x : EvalState ε σ α) (s : σ) (w : Void IO.RealWorld) :
    x.run.run s w = match x s w with
      | .ok a t w' => .ok (.ok a, t) w'
      | .error e t w' => .ok (.error e, t) w'
      | .ioError e w' => .error e w' := rfl

theorem bind_world (x : EvalState ε σ α) (f : α → EvalState ε σ β)
    (s : σ) (w : Void IO.RealWorld) :
    (x >>= f) s w = match x s w with
      | .ok a t w' => f a t w'
      | .error e t w' => .error e t w'
      | .ioError e w' => .ioError e w' := rfl

theorem catch_world (x : EvalState ε σ α) (h : ε → EvalState ε σ α)
    (s : σ) (w : Void IO.RealWorld) :
    (tryCatch x h) s w = match x s w with
      | .ok a t w' => .ok a t w'
      | .error e t w' => h e t w'
      | .ioError e w' => .ioError e w' := rfl

theorem lift_world (io : IO α) (s : σ) (w : Void IO.RealWorld) :
    (liftM io : EvalState ε σ α) s w = match io w with
      | .ok a w' => .ok a s w'
      | .error e w' => .ioError e w' := rfl

/-- Lifting a sequence of IO actions together or separately gives exactly
    the same evaluator action, including host failures and the final token. -/
theorem lift_bind (x : IO α) (f : α → IO β) :
    (liftM (x >>= f) : EvalState ε σ β) = (liftM x >>= fun a => liftM (f a)) := by
  funext s w
  rw [lift_world, bind_world, lift_world]
  change (match EST.bind x f w with
    | .ok b w' => EvalResult.ok b s w'
    | .error e w' => EvalResult.ioError e w') = _
  unfold EST.bind
  cases x w <;> rfl

theorem run_ofRun (x : StateT σ IO (Except ε α)) : (ofRun x).run = x := by
  apply StateT.ext
  intro s
  funext w
  rw [run_world]
  unfold ofRun
  cases x.run s w with
  | error => rfl
  | ok y => obtain ⟨r, t⟩ := y; cases r <;> rfl

theorem prior_ofPrior (x : Prior ε σ α) : (ofPrior x).prior = x :=
  ExceptT.ext (run_ofRun x.run)

theorem ofPrior_prior (x : EvalState ε σ α) : ofPrior x.prior = x := by
  funext s w
  unfold ofPrior ofRun prior ExceptT.mk ExceptT.run
  rw [run_world]
  cases x s w <;> rfl

theorem ext {x y : EvalState ε σ α} (eq : x.run = y.run) : x = y := by
  rw [← ofPrior_prior x, ← ofPrior_prior y]
  exact congrArg ofPrior (ExceptT.ext eq)

theorem run_pure (a : α) : (pure a : EvalState ε σ α).run = pure (.ok a) := rfl
theorem run_throw {e : ε} : (throw e : EvalState ε σ α).run = pure (.error e) := rfl

theorem run_bind (x : EvalState ε σ α) (f : α → EvalState ε σ β) :
    (x >>= f).run = (do
      match ← x.run with
      | .ok a => (f a).run
      | .error e => pure (.error e)) := by
  apply StateT.ext
  intro s
  funext w
  rw [run_world]
  change _ = EST.bind (x.run.run s) _ w
  unfold EST.bind
  rw [run_world, bind_world]
  cases x s w <;> rfl

theorem run_tryCatch (x : EvalState ε σ α) (h : ε → EvalState ε σ α) :
    (tryCatch x h).run = (do
      match ← x.run with
      | .ok a => pure (.ok a)
      | .error e => (h e).run) := by
  apply StateT.ext
  intro s
  funext w
  rw [run_world]
  change _ = EST.bind (x.run.run s) _ w
  unfold EST.bind
  rw [run_world, catch_world]
  cases x s w <;> rfl

theorem prior_pure (a : α) : (pure a : EvalState ε σ α).prior = pure a := rfl
theorem prior_throw (e : ε) : (throw e : EvalState ε σ α).prior = throw e := rfl

theorem prior_bind (x : EvalState ε σ α) (f : α → EvalState ε σ β) :
    (x >>= f).prior = (x.prior >>= fun a => (f a).prior) :=
  ExceptT.ext (run_bind x f)

theorem prior_map (x : EvalState ε σ α) (f : α → β) :
    (f <$> x).prior = (f <$> x.prior) :=
  prior_bind x (fun a => pure (f a))

theorem prior_tryCatch (x : EvalState ε σ α) (h : ε → EvalState ε σ α) :
    (tryCatch x h).prior = tryCatch x.prior (fun e => (h e).prior) := by
  apply ExceptT.ext
  change (tryCatch x h).run = _
  rw [run_tryCatch]
  change _ = (ExceptT.tryCatch x.prior (fun e => (h e).prior)).run
  unfold ExceptT.tryCatch ExceptT.mk ExceptT.run
  apply congrArg (fun k : Except ε α → StateT σ IO (Except ε α) => x.run >>= k)
  funext r
  cases r <;> rfl

theorem prior_get : (get : EvalState ε σ σ).prior = get := rfl
theorem prior_set (t : σ) : (set t : EvalState ε σ Unit).prior = set t := rfl
theorem prior_modifyGet (f : σ → α × σ) :
    (modifyGet f : EvalState ε σ α).prior = modifyGet f := rfl

theorem prior_modify (f : σ → σ) :
    (modify f : EvalState ε σ Unit).prior = modify f := rfl

theorem prior_lift (io : IO α) :
    (liftM io : EvalState ε σ α).prior = liftM io := by
  apply ExceptT.ext
  apply StateT.ext
  intro s
  funext w
  change (liftM io : EvalState ε σ α).run.run s w = EST.bind (EST.bind io _) _ w
  unfold EST.bind
  rw [run_world]
  rw [lift_world]
  cases io w <;> rfl

/-- A host IO failure bypasses even an enclosing language-error handler. -/
theorem lift_error (io : IO α) (s : σ) (w w' : Void IO.RealWorld)
    (err : IO.Error) (failure : io w = .error err w') (h : ε → EvalState ε σ α) :
    (tryCatch (liftM io) h).run.run s w = .error err w' := by
  rw [run_world]
  rw [catch_world, lift_world, failure]

theorem laws : LawfulMonad (EvalState ε σ) := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_
  · intro α x
    funext s w
    change EvalState.bind x (fun y => EvalState.pure (id y)) s w = x s w
    unfold EvalState.bind
    cases x s w <;> rfl
  · intro α β x f
    rfl
  · intro α β γ x f g
    funext s w
    change EvalState.bind (EvalState.bind x f) g s w = EvalState.bind x _ s w
    unfold EvalState.bind
    cases x s w <;> rfl

end NixLean.Runtime.EvalState
