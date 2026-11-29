import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74728
-- A circuit of 13 gates, checked here on the 25 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [13, 20]⟩, ⟨.not, [21]⟩], 22⟩

theorem gatesOk : PEqualNP.MetaComplexity.FanInTwo CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_74728

theorem PEqualNP.Outside.L_meta_74728 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983523 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74728.CC, PEqualNP.Outside.L_meta_74728.gatesOk, PEqualNP.Outside.L_meta_74728.back, by decide, by decide +kernel⟩
