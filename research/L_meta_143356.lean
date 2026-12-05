import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143356_aux

/-- An explicit circuit of 4 gates (exact SAT synthesis), checked on all 64 inputs. -/
def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 5],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 6],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [7],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 8]] 9

end PEqualNP.Outside.L_meta_143356_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19140590487470284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143356_aux.wit, by simp [PEqualNP.Outside.L_meta_143356_aux.wit, PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
