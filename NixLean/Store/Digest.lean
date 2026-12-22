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

/-! The library defines each word operation as an ordinary function. These
local copies unfold to the same terms, with the rotation distances reduced
to literals, and are always inlined into the loops below. -/

@[always_inline, inline] private def bigSigma0 (x : UInt32) : UInt32 :=
  ((x >>> 2) ||| (x <<< 30)) ^^^ ((x >>> 13) ||| (x <<< 19)) ^^^ ((x >>> 22) ||| (x <<< 10))

@[always_inline, inline] private def bigSigma1 (x : UInt32) : UInt32 :=
  ((x >>> 6) ||| (x <<< 26)) ^^^ ((x >>> 11) ||| (x <<< 21)) ^^^ ((x >>> 25) ||| (x <<< 7))

@[always_inline, inline] private def sigma0 (x : UInt32) : UInt32 :=
  ((x >>> 7) ||| (x <<< 25)) ^^^ ((x >>> 18) ||| (x <<< 14)) ^^^ (x >>> 3)

@[always_inline, inline] private def sigma1 (x : UInt32) : UInt32 :=
  ((x >>> 17) ||| (x <<< 15)) ^^^ ((x >>> 19) ||| (x <<< 13)) ^^^ (x >>> 10)

@[always_inline, inline] private def choose (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (~~~x &&& z)

@[always_inline, inline] private def majority (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[always_inline, inline] private def byte (p : ByteArray) (i : Nat) : UInt32 :=
  (if h : i < p.size then p[i] else 0).toUInt32

@[always_inline, inline] private def word (p : ByteArray) (off i : Nat) : UInt32 :=
  let at' := off + 4 * i
  (byte p at' <<< 24) ||| ((byte p (at' + 1) <<< 16) |||
    ((byte p (at' + 2) <<< 8) ||| byte p (at' + 3)))

private theorem bigSigma0_eq (x : UInt32) : bigSigma0 x = Fast.«Σ0» x := rfl
private theorem bigSigma1_eq (x : UInt32) : bigSigma1 x = Fast.«Σ1» x := rfl
private theorem word_eq (p : ByteArray) (off i : Nat) : word p off i = Fast.wordAt p off i := rfl

/-- Seed the schedule directly from the padded input. -/
private def seed (p : ByteArray) (off n : Nat) (bound : n ≤ 16) : Vector UInt32 64 :=
  Nat.fold n (fun i _ acc => acc.set i (word p off i) (by omega))
    (Vector.replicate 64 0)

@[inline] private def extend (i : Nat) (hi : i < 48) (acc : Vector UInt32 64) : Vector UInt32 64 :=
  have h2 : i + 14 < 64 := by omega
  have h7 : i + 9 < 64 := by omega
  have h15 : i + 1 < 64 := by omega
  have h16 : i < 64 := by omega
  acc.set (i + 16) (sigma1 acc[i + 14] + acc[i + 9] + sigma0 acc[i + 1] + acc[i]) (by omega)

private def table (p : ByteArray) (off : Nat) : Vector UInt32 64 :=
  Nat.fold 48 extend (seed p off 16 (by decide))

@[inline] private def step (words : Vector UInt32 64) (i : Nat) (hi : i < 64)
    (r : Registers) : Registers :=
  let t1 := r.h + bigSigma1 r.e + choose r.e r.f r.g + Fast.K[i] + words[i]
  let t2 := bigSigma0 r.a + majority r.a r.b r.c
  ⟨t1 + t2, r.a, r.b, r.c, r.d + t1, r.e, r.f, r.g⟩

/-- All eight registers are loop arguments. No record exists until the last
    round. The remaining count supplies the termination argument. -/
private def rounds (words : Vector UInt32 64) : (n i : Nat) → i + n = 64 →
    (a b c d e f g h : UInt32) → Registers
  | 0, _, _, a, b, c, d, e, f, g, h => ⟨a, b, c, d, e, f, g, h⟩
  | n + 1, i, bound, a, b, c, d, e, f, g, h =>
    have hi : i < 64 := by omega
    let t1 := h + bigSigma1 e + choose e f g + Fast.K[i] + words[i]
    let t2 := bigSigma0 a + majority a b c
    rounds words n (i + 1) (by omega) (t1 + t2) a b c (d + t1) e f g

@[inline] private def combine (x y : Registers) : Registers :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
   x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

private def block (p : ByteArray) (off : Nat) (s : Registers) : Registers :=
  combine s (rounds (table p off) 64 0 rfl s.a s.b s.c s.d s.e s.f s.g s.h)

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
  have same : @extend = @Fast.scheduleStep := rfl
  unfold table Fast.schedule
  rw [same]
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

/-- Starting the argument loop at round i after folding the first i rounds
    gives the complete fold. -/
private theorem rounds_eq (words : Vector UInt32 64) (s : Registers) (n i : Nat)
    (bound : i + n = 64) :
    let r := Nat.fold i (fun j hj => step words j (by omega)) s
    rounds words n i bound r.a r.b r.c r.d r.e r.f r.g r.h =
      Nat.fold 64 (step words) s := by
  induction n generalizing i with
  | zero =>
    have : i = 64 := by omega
    subst i
    rfl
  | succ n ih =>
    have next := ih (i + 1) (by omega)
    rw [Nat.fold_succ] at next
    exact next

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
  have run : rounds (table p off) 64 0 rfl s.a s.b s.c s.d s.e s.f s.g s.h =
      Nat.fold 64 (step (table p off)) s := rounds_eq (table p off) s 64 0 rfl
  rw [block, run, combine_eq, Fast.fold_abs readback 64 _ _ (step_eq (table p off)), table_eq]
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
