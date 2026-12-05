import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154730_aux

/-- An explicit circuit of 4 gates (exact SAT synthesis), checked on all 64 inputs. -/
def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 5],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [2],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 7],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 8]] 9

end PEqualNP.Outside.L_meta_154730_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154730 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415776319703690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154730_aux.wit, by simp [PEqualNP.Outside.L_meta_154730_aux.wit, PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
