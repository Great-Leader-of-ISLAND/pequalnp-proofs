import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69789
-- A circuit of 7 gates, checked here on the 25 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

theorem gatesOk : PEqualNP.MetaComplexity.FanInTwo CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_69789

theorem PEqualNP.Outside.L_meta_69789 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7475331 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_69789.CC, PEqualNP.Outside.L_meta_69789.gatesOk, PEqualNP.Outside.L_meta_69789.back, by decide, by decide +kernel⟩
