import Std

namespace NixLean.Runtime

/-- Like EST.Out, each branch returns the current IO token. A language
    result also carries the machine. A host failure bypasses that layer. -/
inductive EvalResult (ε σ α : Type) where
  | ok : α → σ → Void IO.RealWorld → EvalResult ε σ α
  | error : ε → σ → Void IO.RealWorld → EvalResult ε σ α
  | ioError : IO.Error → Void IO.RealWorld → EvalResult ε σ α

/-- Pass the world token exactly once, either to the next action or to
    its caller. The only IO transitions come from lifting an IO action. -/
def EvalState (ε σ α : Type) := σ → Void IO.RealWorld → EvalResult ε σ α

namespace EvalState
variable {ε σ α β : Type}

@[always_inline, inline]
protected def pure (x : α) : EvalState ε σ α :=
  fun s w => .ok x s w

@[always_inline, inline]
protected def bind (x : EvalState ε σ α) (f : α → EvalState ε σ β) : EvalState ε σ β :=
  fun s w => match x s w with
    | .ok a t w' => f a t w'
    | .error e t w' => .error e t w'
    | .ioError e w' => .ioError e w'

instance : Monad (EvalState ε σ) where
  pure := EvalState.pure
  bind := EvalState.bind

instance : MonadStateOf σ (EvalState ε σ) where
  get := fun s w => .ok s s w
  set t := fun _ w => .ok () t w
  modifyGet f := fun s w =>
    let (a, t) := f s
    .ok a t w

instance : MonadExceptOf ε (EvalState ε σ) where
  throw e := fun s w => .error e s w
  tryCatch x h := fun s w => match x s w with
    | .ok a t w' => .ok a t w'
    | .error e t w' => h e t w'
    | .ioError e w' => .ioError e w'

instance : MonadLift IO (EvalState ε σ) where
  monadLift io := fun s w => match io w with
    | .ok a w' => .ok a s w'
    | .error e w' => .ioError e w'

/-- Restore the split result at the observation boundary. -/
@[inline] def run (x : EvalState ε σ α) : StateT σ IO (Except ε α) :=
  fun s w => match x s w with
    | .ok a t w' => .ok (.ok a, t) w'
    | .error e t w' => .ok (.error e, t) w'
    | .ioError e w' => .error e w'

end EvalState
end NixLean.Runtime
