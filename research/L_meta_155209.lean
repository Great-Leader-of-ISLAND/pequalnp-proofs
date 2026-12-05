import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155209_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_155209_aux

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155209 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600444396272635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_155209_aux.witness, PEqualNP.Outside.L_meta_155209_aux.basis, by decide, by decide +kernel⟩
