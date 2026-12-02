import PEqualNP.Defs

namespace PEqualNP.Outside.Co_two_not_upper_127472

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.Co_two_not_upper_127472

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.Co_two_not_upper_127472 : PEqualNP.MetaComplexity.HasCircuitSize 6
  (fun x : Fin 6 → Bool => (14723674968864011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.Co_two_not_upper_127472.witness, by simp [PEqualNP.Outside.Co_two_not_upper_127472.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
