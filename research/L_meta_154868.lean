import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154868_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [6, 8]⟩], 9⟩

theorem basis : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_154868_aux

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154868 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410856568221368448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154868_aux.witness, PEqualNP.Outside.L_meta_154868_aux.basis, by decide, by decide +kernel⟩
