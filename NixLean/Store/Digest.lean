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
to literals, and are always inlined into the block below. -/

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

/-- Sixteen consecutive schedule words. Inlining turns the fields into
    local scalars, so no window is allocated. -/
private structure Window where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

@[always_inline, inline] private def grow (w14 w9 w1 w0 : UInt32) : UInt32 :=
  sigma1 w14 + w9 + sigma0 w1 + w0

/-- The next sixteen words of the schedule. -/
@[always_inline, inline] private def Window.next (w : Window) : Window :=
  let v0 := grow w.w14 w.w9 w.w1 w.w0
  let v1 := grow w.w15 w.w10 w.w2 w.w1
  let v2 := grow v0 w.w11 w.w3 w.w2
  let v3 := grow v1 w.w12 w.w4 w.w3
  let v4 := grow v2 w.w13 w.w5 w.w4
  let v5 := grow v3 w.w14 w.w6 w.w5
  let v6 := grow v4 w.w15 w.w7 w.w6
  let v7 := grow v5 v0 w.w8 w.w7
  let v8 := grow v6 v1 w.w9 w.w8
  let v9 := grow v7 v2 w.w10 w.w9
  let v10 := grow v8 v3 w.w11 w.w10
  let v11 := grow v9 v4 w.w12 w.w11
  let v12 := grow v10 v5 w.w13 w.w12
  let v13 := grow v11 v6 w.w14 w.w13
  let v14 := grow v12 v7 w.w15 w.w14
  let v15 := grow v13 v8 v0 w.w15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

@[always_inline, inline] private def one (k w : UInt32) (r : Registers) : Registers :=
  let t1 := r.h + bigSigma1 r.e + choose r.e r.f r.g + k + w
  let t2 := bigSigma0 r.a + majority r.a r.b r.c
  ⟨t1 + t2, r.a, r.b, r.c, r.d + t1, r.e, r.f, r.g⟩

/-- Sixteen rounds starting at round i. -/
@[always_inline, inline] private def sixteen (i : Nat) (h : i + 16 ≤ 64) (w : Window)
    (r : Registers) : Registers :=
  let r := one Fast.K[i + 0] w.w0 r
  let r := one Fast.K[i + 1] w.w1 r
  let r := one Fast.K[i + 2] w.w2 r
  let r := one Fast.K[i + 3] w.w3 r
  let r := one Fast.K[i + 4] w.w4 r
  let r := one Fast.K[i + 5] w.w5 r
  let r := one Fast.K[i + 6] w.w6 r
  let r := one Fast.K[i + 7] w.w7 r
  let r := one Fast.K[i + 8] w.w8 r
  let r := one Fast.K[i + 9] w.w9 r
  let r := one Fast.K[i + 10] w.w10 r
  let r := one Fast.K[i + 11] w.w11 r
  let r := one Fast.K[i + 12] w.w12 r
  let r := one Fast.K[i + 13] w.w13 r
  let r := one Fast.K[i + 14] w.w14 r
  let r := one Fast.K[i + 15] w.w15 r
  r

@[always_inline, inline] private def first (p : ByteArray) (off : Nat) : Window :=
  ⟨word p off 0, word p off 1, word p off 2, word p off 3,
   word p off 4, word p off 5, word p off 6, word p off 7,
   word p off 8, word p off 9, word p off 10, word p off 11,
   word p off 12, word p off 13, word p off 14, word p off 15⟩

@[inline] private def combine (x y : Registers) : Registers :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
   x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

/-- One block without arrays or loop counters. -/
private def block (p : ByteArray) (off : Nat) (s : Registers) : Registers :=
  let w := first p off
  let r := sixteen 0 (by decide) w s
  let w := w.next
  let r := sixteen 16 (by decide) w r
  let w := w.next
  let r := sixteen 32 (by decide) w r
  let w := w.next
  combine s (sixteen 48 (by decide) w r)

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

private def step (words : Vector UInt32 64) (i : Nat) (hi : i < 64) (r : Registers) : Registers :=
  one Fast.K[i] words[i] r

/-- The window of a complete schedule starting at word i. -/
private def window (t : Vector UInt32 64) (i : Nat) (h : i + 16 ≤ 64) : Window :=
  ⟨t[i + 0], t[i + 1], t[i + 2], t[i + 3], t[i + 4], t[i + 5],
   t[i + 6], t[i + 7], t[i + 8], t[i + 9], t[i + 10], t[i + 11],
   t[i + 12], t[i + 13], t[i + 14], t[i + 15]⟩

private theorem scheduleStep_get (i : Nat) (hi : i < 48) (t : Vector UInt32 64)
    (j : Nat) (hj : j < 64) : (Fast.scheduleStep i hi t)[j] =
      if i + 16 = j then grow t[i + 14] t[i + 9] t[i + 1] t[i] else t[j] := by
  rw [Fast.scheduleStep, Vector.getElem_set]
  rfl

/-- Words below the current position are final. -/
private theorem fold_stable (t : Vector UInt32 64) (n total : Nat) (bound : total ≤ 48)
    (hn : n ≤ total) (j : Nat) (hj : j < n + 16) :
    (Nat.fold total (fun i hi => Fast.scheduleStep i (by omega)) t)[j]'(by omega) =
      (Nat.fold n (fun i hi => Fast.scheduleStep i (by omega)) t)[j]'(by omega) := by
  induction total with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ total ih =>
    by_cases same : n = total + 1
    · subst n
      rfl
    · rw [Nat.fold_succ, scheduleStep_get, ite_eq_right (by omega)]
      exact ih (by omega) (by omega)

private theorem schedule_first (w : Vector UInt32 16) (i : Nat) (hi : i < 16) :
    (Fast.schedule w)[i]'(by omega) = w[i] := by
  rw [Fast.schedule]
  refine (fold_stable (Fast.scheduleInit w) 0 48 (by decide) (by decide) i (by omega)).trans ?_
  rw [Nat.fold_zero, Fast.scheduleInit, Vec.getElem_ofFn, dite_eq_left hi]

/-- Every later word satisfies the recurrence in the finished table. -/
private theorem schedule_next (w : Vector UInt32 16) (i : Nat) (hi : i < 48) :
    (Fast.schedule w)[i + 16]'(by omega) =
      grow (Fast.schedule w)[i + 14] (Fast.schedule w)[i + 9]
        (Fast.schedule w)[i + 1] (Fast.schedule w)[i] := by
  have stop := fold_stable (Fast.scheduleInit w) (i + 1) 48 (by decide) (by omega) (i + 16) (by omega)
  have past (j : Nat) (hj : j < i + 16) :=
    fold_stable (Fast.scheduleInit w) i 48 (by decide) (by omega) j hj
  unfold Fast.schedule
  refine stop.trans ?_
  rw [Nat.fold_succ, scheduleStep_get, ite_eq_left rfl]
  rw [← past (i + 14) (by omega), ← past (i + 9) (by omega), ← past (i + 1) (by omega),
    ← past i (by omega)]

private theorem window_first (p : ByteArray) (off : Nat) :
    first p off = window (Fast.schedule (Fast.wordsAt p off)) 0 (by decide) := by
  have e (j : Nat) (hj : j < 16) :
      word p off j = (Fast.schedule (Fast.wordsAt p off))[0 + j] := by
    simp only [Nat.zero_add]
    rw [schedule_first _ _ hj, Fast.wordsAt, Vec.getElem_ofFn, word_eq]
  unfold first window
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide), e 8 (by decide), e 9 (by decide), e 10 (by decide), e 11 (by decide), e 12 (by decide), e 13 (by decide), e 14 (by decide), e 15 (by decide)]

private theorem window_next (w : Vector UInt32 16) (i : Nat) (h : i + 32 ≤ 64) :
    (window (Fast.schedule w) i (by omega)).next = window (Fast.schedule w) (i + 16) (by omega) := by
  have recur (j : Nat) (hj : j < 16) := schedule_next w (i + j) (by omega)
  have shift (a b : Nat) (ha : a < 64) (e : a = b) :
      (Fast.schedule w)[a] = (Fast.schedule w)[b]'(e ▸ ha) := by subst e; rfl
  have e0 : (Fast.schedule w)[i + 16 + 0] = grow (Fast.schedule w)[i + 14] (Fast.schedule w)[i + 9] (Fast.schedule w)[i + 1] (Fast.schedule w)[i + 0] := by
    rw [shift (i + 16 + 0) (i + 0 + 16) (by omega) (by omega), recur 0 (by decide)]
  have e1 : (Fast.schedule w)[i + 16 + 1] = grow (Fast.schedule w)[i + 15] (Fast.schedule w)[i + 10] (Fast.schedule w)[i + 2] (Fast.schedule w)[i + 1] := by
    rw [shift (i + 16 + 1) (i + 1 + 16) (by omega) (by omega), recur 1 (by decide)]
  have e2 : (Fast.schedule w)[i + 16 + 2] = grow (Fast.schedule w)[i + 16 + 0] (Fast.schedule w)[i + 11] (Fast.schedule w)[i + 3] (Fast.schedule w)[i + 2] := by
    rw [shift (i + 16 + 2) (i + 2 + 16) (by omega) (by omega), recur 2 (by decide)]
  have e3 : (Fast.schedule w)[i + 16 + 3] = grow (Fast.schedule w)[i + 16 + 1] (Fast.schedule w)[i + 12] (Fast.schedule w)[i + 4] (Fast.schedule w)[i + 3] := by
    rw [shift (i + 16 + 3) (i + 3 + 16) (by omega) (by omega), recur 3 (by decide)]
  have e4 : (Fast.schedule w)[i + 16 + 4] = grow (Fast.schedule w)[i + 16 + 2] (Fast.schedule w)[i + 13] (Fast.schedule w)[i + 5] (Fast.schedule w)[i + 4] := by
    rw [shift (i + 16 + 4) (i + 4 + 16) (by omega) (by omega), recur 4 (by decide)]
  have e5 : (Fast.schedule w)[i + 16 + 5] = grow (Fast.schedule w)[i + 16 + 3] (Fast.schedule w)[i + 14] (Fast.schedule w)[i + 6] (Fast.schedule w)[i + 5] := by
    rw [shift (i + 16 + 5) (i + 5 + 16) (by omega) (by omega), recur 5 (by decide)]
  have e6 : (Fast.schedule w)[i + 16 + 6] = grow (Fast.schedule w)[i + 16 + 4] (Fast.schedule w)[i + 15] (Fast.schedule w)[i + 7] (Fast.schedule w)[i + 6] := by
    rw [shift (i + 16 + 6) (i + 6 + 16) (by omega) (by omega), recur 6 (by decide)]
  have e7 : (Fast.schedule w)[i + 16 + 7] = grow (Fast.schedule w)[i + 16 + 5] (Fast.schedule w)[i + 16 + 0] (Fast.schedule w)[i + 8] (Fast.schedule w)[i + 7] := by
    rw [shift (i + 16 + 7) (i + 7 + 16) (by omega) (by omega), recur 7 (by decide)]
  have e8 : (Fast.schedule w)[i + 16 + 8] = grow (Fast.schedule w)[i + 16 + 6] (Fast.schedule w)[i + 16 + 1] (Fast.schedule w)[i + 9] (Fast.schedule w)[i + 8] := by
    rw [shift (i + 16 + 8) (i + 8 + 16) (by omega) (by omega), recur 8 (by decide)]
  have e9 : (Fast.schedule w)[i + 16 + 9] = grow (Fast.schedule w)[i + 16 + 7] (Fast.schedule w)[i + 16 + 2] (Fast.schedule w)[i + 10] (Fast.schedule w)[i + 9] := by
    rw [shift (i + 16 + 9) (i + 9 + 16) (by omega) (by omega), recur 9 (by decide)]
  have e10 : (Fast.schedule w)[i + 16 + 10] = grow (Fast.schedule w)[i + 16 + 8] (Fast.schedule w)[i + 16 + 3] (Fast.schedule w)[i + 11] (Fast.schedule w)[i + 10] := by
    rw [shift (i + 16 + 10) (i + 10 + 16) (by omega) (by omega), recur 10 (by decide)]
  have e11 : (Fast.schedule w)[i + 16 + 11] = grow (Fast.schedule w)[i + 16 + 9] (Fast.schedule w)[i + 16 + 4] (Fast.schedule w)[i + 12] (Fast.schedule w)[i + 11] := by
    rw [shift (i + 16 + 11) (i + 11 + 16) (by omega) (by omega), recur 11 (by decide)]
  have e12 : (Fast.schedule w)[i + 16 + 12] = grow (Fast.schedule w)[i + 16 + 10] (Fast.schedule w)[i + 16 + 5] (Fast.schedule w)[i + 13] (Fast.schedule w)[i + 12] := by
    rw [shift (i + 16 + 12) (i + 12 + 16) (by omega) (by omega), recur 12 (by decide)]
  have e13 : (Fast.schedule w)[i + 16 + 13] = grow (Fast.schedule w)[i + 16 + 11] (Fast.schedule w)[i + 16 + 6] (Fast.schedule w)[i + 14] (Fast.schedule w)[i + 13] := by
    rw [shift (i + 16 + 13) (i + 13 + 16) (by omega) (by omega), recur 13 (by decide)]
  have e14 : (Fast.schedule w)[i + 16 + 14] = grow (Fast.schedule w)[i + 16 + 12] (Fast.schedule w)[i + 16 + 7] (Fast.schedule w)[i + 15] (Fast.schedule w)[i + 14] := by
    rw [shift (i + 16 + 14) (i + 14 + 16) (by omega) (by omega), recur 14 (by decide)]
  have e15 : (Fast.schedule w)[i + 16 + 15] = grow (Fast.schedule w)[i + 16 + 13] (Fast.schedule w)[i + 16 + 8] (Fast.schedule w)[i + 16 + 0] (Fast.schedule w)[i + 15] := by
    rw [shift (i + 16 + 15) (i + 15 + 16) (by omega) (by omega), recur 15 (by decide)]
  unfold Window.next window
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]

/-- A group of rounds extends a fold over the first i steps. -/
private theorem sixteen_eq (t : Vector UInt32 64) (s : Registers) (i : Nat) (h : i + 16 ≤ 64) :
    sixteen i h (window t i h)
        (Nat.fold i (fun j hj => step t j (by omega)) s) =
      Nat.fold (i + 16) (fun j hj => step t j (by omega)) s := by
  simp only [Nat.fold_succ]
  rfl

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
  let t := Fast.schedule (Fast.wordsAt p off)
  have run : block p off s = combine s (Nat.fold 64 (step t) s) := by
    unfold block
    simp only [window_first]
    rw [window_next _ 0 (by decide), window_next _ 16 (by decide), window_next _ 32 (by decide)]
    apply congrArg (combine s)
    have a := sixteen_eq t s 0 (by decide)
    have b := sixteen_eq t s 16 (by decide)
    have c := sixteen_eq t s 32 (by decide)
    have d := sixteen_eq t s 48 (by decide)
    rw [Nat.fold_zero] at a
    rw [← a] at b
    rw [← b] at c
    rw [← c] at d
    exact d
  rw [run, combine_eq, Fast.fold_abs readback 64 _ _ (step_eq t)]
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
