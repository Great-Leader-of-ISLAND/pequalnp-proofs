import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152845_aux

/-- An explicit circuit of 5 gates (exact SAT synthesis), checked on all 64 inputs. -/
def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 2],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 7],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [8],
    PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 9]] 10

end PEqualNP.Outside.L_meta_152845_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152845 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1073758208250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152845_aux.wit, by simp [PEqualNP.Outside.L_meta_152845_aux.wit, PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
