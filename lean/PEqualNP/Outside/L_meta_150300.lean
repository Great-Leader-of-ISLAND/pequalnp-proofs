import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150300_aux

/-- An explicit circuit of 5 gates (exact SAT synthesis), checked on all 64 inputs. -/
def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 3],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 4],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 7],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [8],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 9]] 10

end PEqualNP.Outside.L_meta_150300_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906293374975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150300_aux.wit, by simp [PEqualNP.Outside.L_meta_150300_aux.wit, PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
