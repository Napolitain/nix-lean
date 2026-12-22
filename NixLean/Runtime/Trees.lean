import Std.Data.TreeMap

/-! Std compiles tree union and intersection once, so every key comparison
    goes through a closure. These copies unfold at the call site, and the
    compiler specializes their loops for string keys. Each is equal to the
    library operation by definition, including the shape of the tree. -/

namespace NixLean.Trees

open Std.DTreeMap.Internal

variable {β : Type}

@[inline] def union (a b : Std.TreeMap String β) : Std.TreeMap String β :=
  ⟨⟨if a.inner.inner.size ≤ b.inner.inner.size then
      (b.inner.inner.insertManyIfNew a.inner.inner b.inner.wf.balanced).val
    else (a.inner.inner.insertMany b.inner.inner a.inner.wf.balanced).val,
    (a ∪ b).inner.wf⟩⟩

theorem union_eq (a b : Std.TreeMap String β) : union a b = a ∪ b := rfl

@[inline] def inter (a b : Std.TreeMap String β) : Std.TreeMap String β :=
  ⟨⟨if a.inner.inner.size ≤ b.inner.inner.size then
      (a.inner.inner.filter (fun k _ => b.inner.inner.contains k) a.inner.wf.balanced).impl
    else (b.inner.inner.foldl (fun out k _ => Impl.interSmallerFn a.inner.inner out k)
      ⟨.empty, Impl.balanced_empty⟩).1,
    (a ∩ b).inner.wf⟩⟩

theorem inter_eq (a b : Std.TreeMap String β) : inter a b = a ∩ b := rfl

end NixLean.Trees
