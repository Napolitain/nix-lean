/-! Data that lives until the process ends. -/
namespace NixLean.Runtime

private unsafe def frozenImpl {α : Type} (a : α) : α :=
  match unsafeBaseIO (_root_.Runtime.markPersistent a) with
  | a => a

/-- The same value. The runtime stops counting references to it and to all that
    it contains, and never frees them. Other threads can then read it without
    atomic counter updates. The caller must own everything that the value
    contains: no other thread may hold a counted reference to a part of it. -/
@[implemented_by frozenImpl] def frozen {α : Type} (a : α) : α := a

end NixLean.Runtime
