import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7523
def walk7523 (R : Type) [CommRing R] {S : Type} [DecidableEq S]
    (f : S → S) : Matrix S S R :=
  fun i j => if j = f i then 1 else 0

def steps7523 {S : Type} (f : S → S) : ℕ → S → S
  | 0, i => i
  | n + 1, i => steps7523 f n (f i)

theorem walkPow7523 (R : Type) [CommRing R] {S : Type}
    [Fintype S] [DecidableEq S] (f : S → S) (n : ℕ) (i j : S) :
    (walk7523 R f ^ n) i j = if j = steps7523 f n i then 1 else 0 := by
  induction n generalizing i j with
  | zero => simp [steps7523, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    change (∑ k, (if k = f i then (1 : R) else 0) * (walk7523 R f ^ n) k j) = _
    simp [ite_mul, steps7523, ih]

def move7523 (twist : Bool) (x : ZMod 3 × (ZMod 6 × Bool)) :
    ZMod 3 × (ZMod 6 × Bool) :=
  let w := if x.2.2 then x.2.1 + 1 else x.2.1 - 1
  let j := if twist then (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
  (j, (w, x.2.2))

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
  have fixed : ∀ x : ZMod 3 × (ZMod 6 × Bool), x = PEqualNP.Outside.L_lib_7523.steps7523 (PEqualNP.Outside.L_lib_7523.move7523 false) 6 x := by
    decide +kernel
  have moving : ∀ x : ZMod 3 × (ZMod 6 × Bool), x ≠ PEqualNP.Outside.L_lib_7523.steps7523 (PEqualNP.Outside.L_lib_7523.move7523 true) 6 x := by
    decide +kernel
  have count : Fintype.card (ZMod 3 × (ZMod 6 × Bool)) = 36 := by
    decide +kernel
  apply Prod.ext
  · change (∑ x, (PEqualNP.Outside.L_lib_7523.walk7523 R (PEqualNP.Outside.L_lib_7523.move7523 false) ^ 6) x x) = (36 : R)
    simp only [PEqualNP.Outside.L_lib_7523.walkPow7523, if_pos (fixed _), Finset.sum_const, Finset.card_univ, count]
    <;> simp
  · change (∑ x, (PEqualNP.Outside.L_lib_7523.walk7523 R (PEqualNP.Outside.L_lib_7523.move7523 true) ^ 6) x x) = (0 : R)
    simp only [PEqualNP.Outside.L_lib_7523.walkPow7523, if_neg (moving _), Finset.sum_const_zero]
