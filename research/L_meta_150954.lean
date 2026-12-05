import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150954_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_150954_aux

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150954 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8610882487532388351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150954_aux.witness, PEqualNP.Outside.L_meta_150954_aux.basis, by decide, by decide +kernel⟩
