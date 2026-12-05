import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151230_aux

/-- An explicit circuit of 5 gates (exact SAT synthesis), checked on all 64 inputs. -/
def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 3],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 7],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [8],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 9]] 10

end PEqualNP.Outside.L_meta_151230_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158391019747344384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_151230_aux.wit, by simp [PEqualNP.Outside.L_meta_151230_aux.wit, PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
