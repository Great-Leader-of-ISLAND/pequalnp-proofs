import PEqualNP.Defs
namespace PEqualNP.Outside.Co_divisor_upper_127821
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [2, 14]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [15, 18]⟩], 19⟩
end PEqualNP.Outside.Co_divisor_upper_127821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.Co_divisor_upper_127821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233910565584024124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 :=
  ⟨PEqualNP.Outside.Co_divisor_upper_127821.witness, by simp [PEqualNP.Outside.Co_divisor_upper_127821.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
