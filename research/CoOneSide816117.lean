import PEqualNP.Defs

namespace PEqualNP.Outside.CoOneSide816117

open PEqualNP.CircuitLowerBounds

def table (u : Fin 4) (v : Fin 6) : Bool :=
  (816117 : ℕ).testBit (6 * u.val + v.val)

def witness : Circuit :=
  { gates := [
      ⟨.or, [1, 2]⟩,
      ⟨.or, [10, 3]⟩,
      ⟨.or, [10, 0]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.and, [11, 5]⟩,
      ⟨.and, [12, 6]⟩,
      ⟨.and, [1, 7]⟩,
      ⟨.and, [0, 13]⟩,
      ⟨.or, [14, 15]⟩,
      ⟨.or, [16, 17]⟩,
      ⟨.or, [18, 19]⟩,
      ⟨.or, [20, 4]⟩],
    output := 21 }

lemma witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_represents : PEqualNP.Represents.Represents table witness := by
  decide +kernel

end PEqualNP.Outside.CoOneSide816117

theorem PEqualNP.Outside.CoOneSide816117 :
    PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (816117 : ℕ).testBit (6 * u.val + v.val)) 12 :=
  ⟨PEqualNP.Outside.CoOneSide816117.witness,
    PEqualNP.Outside.CoOneSide816117.witness_mono, by decide,
    PEqualNP.Outside.CoOneSide816117.witness_represents⟩
