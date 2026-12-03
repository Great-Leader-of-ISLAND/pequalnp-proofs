import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7523

open scoped BigOperators

def walk7523 (R : Type) [CommRing R] {S : Type} [DecidableEq S]
    (f : S → S) : Matrix S S R :=
  fun i j => if j = f i then 1 else 0

def steps7523 {S : Type} (f : S → S) : ℕ → S → S
  | 0, i => i
  | n + 1, i => steps7523 f n (f i)

theorem walkPow7523 (R : Type) [CommRing R] {S : Type}
    [Fintype S] [DecidableEq S] (f : S → S) (n : ℕ) (i j : S) :
    (walk7523 R f ^ n) i j = if j = steps7523 f n i then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    by_cases e : i = j
    · subst j
      simp [Matrix.one_apply, steps7523]
    · simp [Matrix.one_apply, steps7523, e, Ne.symm e]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (f i)]
    · change (if f i = f i then (1 : R) else 0) * (walk7523 R f ^ n) (f i) j = _
      rw [if_pos rfl, one_mul]
      exact ih (f i)
    · intro k _ different
      change (if k = f i then (1 : R) else 0) * (walk7523 R f ^ n) k j = 0
      rw [if_neg different, zero_mul]
    · intro absent
      exact False.elim (absent (Finset.mem_univ _))

def move7523 (twist : Bool) (x : ZMod 3 × (ZMod 6 × Bool)) :
    ZMod 3 × (ZMod 6 × Bool) :=
  let w := if x.2.2 then x.2.1 + 1 else x.2.1 - 1
  let j := if twist then (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
  (j, (w, x.2.2))

theorem tracePlain7523 (R : Type) [CommRing R] :
    Matrix.trace (walk7523 R (move7523 false) ^ 6) = 36 := by
  have fixed : ∀ i : ZMod 3 × (ZMod 6 × Bool), i = steps7523 (move7523 false) 6 i := by
    decide +kernel
  calc
    Matrix.trace (walk7523 R (move7523 false) ^ 6) =
        ∑ _i : ZMod 3 × (ZMod 6 × Bool), (1 : R) := by
      unfold Matrix.trace Matrix.diag
      apply Finset.sum_congr rfl
      intro i _
      change (walk7523 R (move7523 false) ^ 6) i i = 1
      rw [walkPow7523, if_pos (fixed i)]
    _ = 36 := by simp [Fintype.card_prod, ZMod.card]

theorem traceTwisted7523 (R : Type) [CommRing R] :
    Matrix.trace (walk7523 R (move7523 true) ^ 6) = 0 := by
  have moving : ∀ i : ZMod 3 × (ZMod 6 × Bool), i ≠ steps7523 (move7523 true) 6 i := by
    decide +kernel
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_eq_zero
  intro i _
  change (walk7523 R (move7523 true) ^ 6) i i = 0
  rw [walkPow7523, if_neg (moving i)]

end PEqualNP.Outside.L_lib_7523

theorem PEqualNP.Outside.L_lib_7523 : ∀ (R : Type) [CommRing R],
  let nextV : ZMod 6 → Bool → ZMod 6 := fun v dir => if dir then v + 1 else v - 1
  let H : Bool → Matrix (ZMod 3 × (ZMod 6 × Bool)) (ZMod 3 × (ZMod 6 × Bool)) R :=
    fun twist x y =>
      let w := nextV x.2.1 x.2.2
      let j : ZMod 3 := if twist then
        (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
      if y = (j, (w, x.2.2)) then 1 else 0
  (Matrix.trace ((H false) ^ 6), Matrix.trace ((H true) ^ 6)) = (36, 0) := by
  intro R inst
  change
    (Matrix.trace (PEqualNP.Outside.L_lib_7523.walk7523 R (PEqualNP.Outside.L_lib_7523.move7523 false) ^ 6),
     Matrix.trace (PEqualNP.Outside.L_lib_7523.walk7523 R (PEqualNP.Outside.L_lib_7523.move7523 true) ^ 6)) = (36, 0)
  rw [PEqualNP.Outside.L_lib_7523.tracePlain7523, PEqualNP.Outside.L_lib_7523.traceTwisted7523]
