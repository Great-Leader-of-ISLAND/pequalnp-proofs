import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131189

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

private def gateOK (g : PEqualNP.CircuitLowerBounds.Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem validGate (g : PEqualNP.CircuitLowerBounds.Gate) (ok : gateOK g = true) :
    (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
  rcases g with ⟨op, ins⟩
  cases op <;> simp_all [gateOK]

private theorem fanChecked : PEqualNP.MetaComplexity.FanInTwo witness := by
  have allOK : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  exact validGate g (List.all_eq_true.mp allOK g hg)

private def pack (a b c d e f : Bool) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private theorem restore (x : Fin 6 → Bool) :
    pack (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
  funext i
  obtain ⟨n, hn⟩ := i
  have cover : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem allRows : ∀ a b c d e f : Bool,
    witness.eval (List.ofFn (pack a b c d e f)) =
      (17834385808392482918 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (pack a b c d e f)) := by
  decide +kernel

theorem result : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17834385808392482918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨witness, fanChecked, by decide +kernel, ?_⟩
  intro x
  simpa only [restore] using (allRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))

end PEqualNP.Outside.L_meta_131189

theorem PEqualNP.Outside.L_meta_131189 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17834385808392482918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Outside.L_meta_131189.result
