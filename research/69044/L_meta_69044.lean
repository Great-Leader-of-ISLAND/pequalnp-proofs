import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69044
-- A circuit of 18 gates, checked here on the 36 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [8, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [0, 17]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 18]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩

theorem gatesOk : PEqualNP.MetaComplexity.Monotone2 CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_69044

theorem PEqualNP.Outside.L_meta_69044 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66131838526 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_69044.CC, PEqualNP.Outside.L_meta_69044.gatesOk, PEqualNP.Outside.L_meta_69044.back, by decide, by decide +kernel⟩
