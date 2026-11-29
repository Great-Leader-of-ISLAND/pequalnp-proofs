import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_42699
-- A circuit of 17 gates found by exact SAT synthesis (vcsynth.py), checked here by evaluation on all 256 inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [21, 22]⟩, ⟨.not, [16]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [25]⟩], 23⟩

theorem fanin : PEqualNP.MetaComplexity.FanInTwo CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_42699

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_42699 : (¬ (¬ (let graph : Nat := 134067336
let a : Nat := 0
let b : Nat := 5
let c : Nat := 3
∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (10+C.size)),
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.output < 10+C.size ∧ C.size ≤ 17 ∧
  ∀ x : Fin 256,
    let bit := fun i : Nat => x.val.testBit i
    let inputs := (List.ofFn (fun i : Fin 8 => bit i.val)) ++ [false,true]
    let cover := ∀ i j : Fin 8, i < j → graph.testBit (j.val*(j.val-1)/2+i.val) = true →
      bit i.val = true ∨ bit j.val = true
    (C.eval inputs = true ↔ cover) ∧
      (cover → (C.wires inputs).getD p.val false = xor (bit a) (bit b) ∧
        (C.wires inputs).getD q.val false = xor (bit b) (bit c))))) := by
  intro h
  apply h
  first
  | (dsimp only; refine ⟨PEqualNP.Outside.L_meta_42699.CC, ⟨24, by decide +kernel⟩, ⟨26, by decide +kernel⟩, PEqualNP.Outside.L_meta_42699.fanin, PEqualNP.Outside.L_meta_42699.back, by decide +kernel, by decide +kernel, ?_⟩; decide +kernel)
  | (refine ⟨PEqualNP.Outside.L_meta_42699.CC, ⟨24, by decide +kernel⟩, ⟨26, by decide +kernel⟩, PEqualNP.Outside.L_meta_42699.fanin, PEqualNP.Outside.L_meta_42699.back, by decide +kernel, by decide +kernel, ?_⟩; dsimp only; decide +kernel)
  | (refine ⟨PEqualNP.Outside.L_meta_42699.CC, ⟨24, by decide +kernel⟩, ⟨26, by decide +kernel⟩, PEqualNP.Outside.L_meta_42699.fanin, PEqualNP.Outside.L_meta_42699.back, by decide +kernel, by decide +kernel, ?_⟩; decide +kernel)
