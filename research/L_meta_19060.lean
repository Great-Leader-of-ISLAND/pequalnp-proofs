import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19060
-- A monotone circuit of 32 gates found by exact SAT synthesis (encsynth.py); every claim below is checked
-- by evaluation on the 16 one-hot inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [19, 6]⟩, ⟨.or, [20, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [25, 14]⟩, ⟨.or, [26, 15]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [28, 8]⟩, ⟨.or, [29, 12]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [31, 9]⟩, ⟨.or, [32, 13]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [34, 10]⟩, ⟨.or, [35, 14]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [37, 11]⟩, ⟨.or, [38, 15]⟩, ⟨.or, [33, 39]⟩, ⟨.or, [30, 36]⟩, ⟨.or, [36, 39]⟩, ⟨.or, [30, 33]⟩, ⟨.or, [21, 27]⟩, ⟨.or, [18, 24]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [18, 21]⟩], 16⟩

-- the wire carrying bit v, and the wire carrying its negation
def pos (v : Fin 4) : ℕ := [40, 42, 44, 46].getD v.val 0
def neg (v : Fin 4) : ℕ := [41, 43, 45, 47].getD v.val 0

theorem mono : PEqualNP.MetaComplexity.Monotone2 CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wires : ∀ v : Fin 4,
    (∀ p : Fin 16, (CC.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD (pos v) false =
      Nat.testBit p.val v.val) ∧
    (∀ p : Fin 16, (CC.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD (neg v) false =
      !(Nat.testBit p.val v.val)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_19060

theorem PEqualNP.Outside.L_meta_19060 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 32 ∧ ∀ v : Fin 4, (∃ w : ℕ, ∀ p : Fin 16, (C.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD w false = Nat.testBit p.val v.val) ∧ (∃ w : ℕ, ∀ p : Fin 16, (C.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD w false = !(Nat.testBit p.val v.val))) := by
  refine ⟨PEqualNP.Outside.L_meta_19060.CC, PEqualNP.Outside.L_meta_19060.mono, by decide +kernel, fun v => ⟨⟨PEqualNP.Outside.L_meta_19060.pos v, (PEqualNP.Outside.L_meta_19060.wires v).1⟩, ⟨PEqualNP.Outside.L_meta_19060.neg v, (PEqualNP.Outside.L_meta_19060.wires v).2⟩⟩⟩
