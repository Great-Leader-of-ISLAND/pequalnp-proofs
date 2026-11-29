import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66532
-- A circuit of 20 gates, checked here on the 36 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 20]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 19]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩

theorem gatesOk : PEqualNP.MetaComplexity.Monotone2 CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_66532

theorem PEqualNP.Outside.L_meta_66532 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66532.CC, PEqualNP.Outside.L_meta_66532.gatesOk, PEqualNP.Outside.L_meta_66532.back, by decide, by decide +kernel⟩
