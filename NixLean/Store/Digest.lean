/-
MIT License

Copyright (c) 2026 The Fold Lab

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Hash.Sha256.Fast

/-!
Scalar storage for the existing lean4-hash implementation.
Adapted from The Fold Lab's Hash/Sha256/Fast.lean, revision
ab7eda433f0390fde7aa240189761540c9744c79. See vendor/lean4-hash/LICENSE.
-/
namespace NixLean.Store
open Hash.Sha256

private structure Registers where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

private def load (v : Fast.St) : Registers :=
  ⟨v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]⟩

private def readback (r : Registers) : Fast.St :=
  #v[r.a, r.b, r.c, r.d, r.e, r.f, r.g, r.h]

/-- Seed the existing schedule directly from the library's word reader. -/
private def seed (p : ByteArray) (off n : Nat) (bound : n ≤ 16) : Vector UInt32 64 :=
  Nat.fold n (fun i _ acc => acc.set i (Fast.wordAt p off i) (by omega))
    (Vector.replicate 64 0)

private def table (p : ByteArray) (off : Nat) : Vector UInt32 64 :=
  Nat.fold 48 Fast.scheduleStep (seed p off 16 (by decide))

@[inline] private def step (words : Vector UInt32 64) (i : Nat) (hi : i < 64)
    (r : Registers) : Registers :=
  let t1 := r.h + Fast.«Σ1» r.e + Fast.Ch r.e r.f r.g + Fast.K[i] + words[i]
  let t2 := Fast.«Σ0» r.a + Fast.Maj r.a r.b r.c
  ⟨t1 + t2, r.a, r.b, r.c, r.d + t1, r.e, r.f, r.g⟩

@[inline] private def combine (x y : Registers) : Registers :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
   x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

private def block (p : ByteArray) (off : Nat) (s : Registers) : Registers :=
  combine s (Nat.fold 64 (step (table p off)) s)

private def blocks (p : ByteArray) : Registers → Nat → Nat → Registers
  | s, 0, _ => s
  | s, n + 1, off => blocks p (block p off s) n (off + 64)

/-- The pinned SHA-256 provider with a specialized layout between input
    padding and final byte serialization. -/
def digest (bytes : ByteArray) : ByteArray :=
  let p := Fast.padBytes bytes
  Fast.squeeze (readback (blocks p (load Fast.H0) (p.size / 64) 0))

/-! The representation proof stays beside the private storage operations. -/

private theorem readback_load (v : Fast.St) : readback (load v) = v := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem seed_get (p : ByteArray) (off n : Nat) (bound : n ≤ 16)
    (i : Nat) (hi : i < 64) :
    (seed p off n bound)[i] = if i < n then Fast.wordAt p off i else 0 := by
  induction n with
  | zero => rw [seed, Nat.fold_zero, Vector.getElem_replicate, ite_eq_right (Nat.not_lt_zero _)]
  | succ n ih =>
    have prev : n ≤ 16 := by omega
    have lt : n < 64 := by omega
    rw [seed, Nat.fold_succ]
    change ((seed p off n prev).set n (Fast.wordAt p off n) lt)[i] = _
    by_cases h : n = i
    · subst i
      rw [Vector.getElem_set_self, ite_eq_left (Nat.lt_succ_self _)]
    · rw [Vector.getElem_set_ne lt hi h, ih prev]
      by_cases smaller : i < n
      · rw [ite_eq_left smaller, ite_eq_left (Nat.lt_succ_of_lt smaller)]
      · rw [ite_eq_right smaller, ite_eq_right (show ¬ i < n + 1 by omega)]

private theorem table_eq (p : ByteArray) (off : Nat) :
    table p off = Fast.schedule (Fast.wordsAt p off) := by
  unfold table Fast.schedule
  apply congrArg (Nat.fold 48 Fast.scheduleStep)
  apply Vector.ext
  intro i hi
  rw [seed_get, Fast.scheduleInit, Vec.getElem_ofFn]
  by_cases h : i < 16
  · rw [ite_eq_left h, dite_eq_left h, Fast.wordsAt, Vec.getElem_ofFn]
  · rw [ite_eq_right h, dite_eq_right h]

private theorem step_eq (words : Vector UInt32 64) (i : Nat) (hi : i < 64)
    (r : Registers) :
    readback (step words i hi r) = Fast.round words i hi (readback r) := rfl

private theorem combine_eq (x y : Registers) :
    readback (combine x y) = Vec.ofFn (fun i : Fin 8 =>
      (readback x)[i.val] + (readback y)[i.val]) := by
  apply Vector.ext
  intro i hi
  rw [Vec.getElem_ofFn]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem block_eq (p : ByteArray) (off : Nat) (s : Registers) :
    readback (block p off s) = Fast.compress (readback s) (Fast.wordsAt p off) := by
  rw [block, combine_eq, Fast.fold_abs readback 64 _ _ (step_eq (table p off)), table_eq]
  rfl

private theorem blocks_eq (p : ByteArray) (s : Registers) (n off : Nat) :
    readback (blocks p s n off) = Fast.hashFrom p (readback s) n off := by
  induction n generalizing s off with
  | zero => rfl
  | succ n ih => rw [blocks, Fast.hashFrom, ih, block_eq]

theorem digest_eq_fast (bytes : ByteArray) :
    digest bytes = Fast.sha256 bytes := by
  simp only [digest, Fast.sha256, Fast.hashAll, blocks_eq, readback_load]

theorem digest_size (bytes : ByteArray) : (digest bytes).size = 32 := by
  rw [digest_eq_fast, Fast.size_sha256]

end NixLean.Store
