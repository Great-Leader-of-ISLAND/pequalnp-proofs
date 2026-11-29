import PEqualNP.Defs

namespace PEqualNP.Outside.Co25014Upper

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates := [
      ⟨.or, [0, 10]⟩,
      ⟨.or, [1, 11]⟩,
      ⟨.or, [2, 13]⟩,
      ⟨.or, [3, 14]⟩,
      ⟨.or, [4, 9]⟩,
      ⟨.or, [5, 8]⟩,
      ⟨.or, [7, 15]⟩,
      ⟨.or, [16, 6]⟩,
      ⟨.or, [20, 22]⟩,
      ⟨.or, [12, 23]⟩,
      ⟨.or, [24, 25]⟩,
      ⟨.or, [16, 18]⟩,
      ⟨.or, [22, 27]⟩,
      ⟨.or, [18, 20]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.or, [6, 15]⟩,
      ⟨.or, [18, 19]⟩,
      ⟨.or, [24, 32]⟩,
      ⟨.and, [17, 26]⟩,
      ⟨.and, [19, 28]⟩,
      ⟨.and, [29, 25]⟩,
      ⟨.and, [30, 31]⟩,
      ⟨.and, [21, 33]⟩,
      ⟨.or, [34, 35]⟩,
      ⟨.or, [36, 37]⟩,
      ⟨.or, [38, 39]⟩,
      ⟨.or, [40, 41]⟩],
    output := 42 }

lemma witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_represents : PEqualNP.Represents.Represents
    (fun u v : Fin 8 => (14500150567228511850 : ℕ).testBit (8 * u.val + v.val)) witness := by
  decide +kernel

end PEqualNP.Outside.Co25014Upper

/-- Archived 27-gate upper bound, separate from the official 26-gate target. -/
theorem PEqualNP.Outside.Co25014Upper :
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (14500150567228511850 : ℕ).testBit (8 * u.val + v.val)) 27 :=
  ⟨PEqualNP.Outside.Co25014Upper.witness,
    PEqualNP.Outside.Co25014Upper.witness_mono, by decide,
    PEqualNP.Outside.Co25014Upper.witness_represents⟩
