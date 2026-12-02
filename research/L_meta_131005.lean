import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131005
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def keep : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩

theorem pad (x : Fin 6 → Bool) :
    Rel 6 8 keep (List.ofFn x) (List.ofFn x ++ [false,true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  by_cases hw : w < 6
  · simp only [wmap, dif_pos hw, keep]
    exact List.getD_append _ _ _ _ (by simpa using hw)
  · have h₁ : (List.ofFn x).length ≤ w := by simpa using Nat.le_of_not_gt hw
    have h₂ : (List.ofFn x ++ [false,true]).length ≤ w - 6 + 8 := by simp; omega
    simp only [wmap, dif_neg hw, List.getD_eq_default _ _ h₁, List.getD_eq_default _ _ h₂]

theorem keepCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 keep C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  change (((C.gates.map (relGate 6 8 keep)).filter _).length) = _
  generalize C.gates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases neg : g.op = GateOp.not <;> simp [relGate, neg, ih] at *

def x (mask : Nat) (i : Fin 6) := mask.testBit i.val

theorem floorProof (C : Circuit) (fan : FanInTwo C)
    (ev : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18374966922701845311 : Nat).testBit (tableIndex x)) : 2 ≤ PEqualNP.NotBracket.notCount C := by
  let D := relabel 6 8 keep C
  have df : FanInTwo D := by
    intro g hg
    obtain ⟨g0, mem, rfl⟩ := List.mem_map.1 hg
    exact ⟨(fan g0 mem).1, by simpa [relGate] using (fan g0 mem).2⟩
  obtain ⟨h, mono, bound, stable⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D df
  have output (z : Fin 6 → Bool) :
      (D.wires (List.ofFn z ++ [false,true])).getD D.output false =
        (18374966922701845311 : Nat).testBit (tableIndex z) :=
    ((rel_fold 6 8 keep C.gates _ _ (pad z)).2.2 C.output).trans (ev z)
  have rise (i j : Nat) (xy : x i ≤ x j)
      (hi : (18374966922701845311 : Nat).testBit (tableIndex (x i)) = true)
      (hj : (18374966922701845311 : Nat).testBit (tableIndex (x j)) = false) :
      h (x i) < h (x j) := by
    apply lt_of_le_of_ne (mono xy)
    intro eq
    have one := stable _ _ xy eq D.output ((output _).trans hi)
    rw [output, hj] at one
    contradiction
  have first := rise 0 16 (by decide) (by decide) (by decide)
  have mid : h (x 16) ≤ h (x 20) := mono (by decide : x 16 ≤ x 20)
  have last := rise 20 52 (by decide) (by decide) (by decide)
  have lim := bound (x 52)
  change h (x 52) < 2 ^ PEqualNP.NotBracket.notCount (relabel 6 8 keep C) at lim
  rw [keepCount] at lim
  by_contra! small
  have cases01 : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases cases01 with zero | one <;> simp_all <;> omega
end PEqualNP.Outside.L_meta_131005

theorem PEqualNP.Outside.L_meta_131005 :
∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18374966922701845311 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C :=
  PEqualNP.Outside.L_meta_131005.floorProof
