import PEqualNP.Co2859Data

namespace Co2859Exact

open Co2859Adaptive Co2859Board Co2859Data

theorem certify (ask : List ℕ → Move) :
    ∃ D E : Finset Move,
      (∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b) ∧
      (∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 ∨ a.2 = b.2 → a = b) ∧ D ≠ E ∧
      ((fun h : List ℕ => (officialSet D (ask h)).card :: h)^[6]) [] =
      ((fun h : List ℕ => (officialSet E (ask h)).card :: h)^[6]) [] := by
  obtain ⟨a,ha,b,hb,different,same⟩ := indistinguishable cnt ask rootGood
  refine ⟨board a,board b,rook_of_word a (legal_of_mem ha),rook_of_word b (legal_of_mem hb),
    fun eq => different (board_injective eq),?_⟩
  simpa only [cnt_eq_official] using same

end Co2859Exact
