import PEqualNP.Defs

namespace PEqualNP.Outside.L_aux_9127715.Protocol

def signedNaeDeletionLit (A : ℕ → Bool) (lit : ℕ) : Bool :=
  A (lit / 2) != (lit % 2 == 1)

def signedNaeDeletionClause (C : List ℕ) (A : ℕ → Bool) : Bool :=
  (List.range C.length).any fun p =>
    (List.range C.length).any fun q =>
      decide (signedNaeDeletionLit A (C.getD p 0) ≠
        signedNaeDeletionLit A (C.getD q 0))

def signedNaeDeletionVerify (F : List (List ℕ)) (W : List (List Bool)) : Bool :=
  (List.range F.length).all fun c =>
    let A : ℕ → Bool := fun v => (W.getD c []).getD v false
    (List.range F.length).all fun d =>
      if d = c then true else signedNaeDeletionClause (F.getD d []) A

theorem deletion_sound (F : List (List ℕ)) (W : List (List Bool))
    (h : signedNaeDeletionVerify F W = true) :
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c →
      ∃ p : ℕ, p < (F.getD d []).length ∧ ∃ q : ℕ, q < (F.getD d []).length ∧
        (A ((F.getD d []).getD p 0 / 2) != ((F.getD d []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD d []).getD q 0 / 2) != ((F.getD d []).getD q 0 % 2 == 1)) := by
  intro c hc
  unfold signedNaeDeletionVerify at h
  have hrow := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  let A : ℕ → Bool := fun v => (W.getD c []).getD v false
  refine ⟨A, ?_⟩
  intro d hd hdc
  have hkeep := List.all_eq_true.mp hrow d (List.mem_range.mpr hd)
  change (if d = c then true else signedNaeDeletionClause (F.getD d []) A) = true at hkeep
  simp only [if_neg hdc] at hkeep
  unfold signedNaeDeletionClause at hkeep
  obtain ⟨p, hp, hqcheck⟩ := List.any_eq_true.mp hkeep
  obtain ⟨q, hq, hsign⟩ := List.any_eq_true.mp hqcheck
  exact ⟨p, List.mem_range.mp hp, q, List.mem_range.mp hq, of_decide_eq_true hsign⟩

end PEqualNP.Outside.L_aux_9127715.Protocol

open PEqualNP.Outside.L_aux_9127715.Protocol in
theorem PEqualNP.Outside.L_aux_9127715 :
let F : List (List ℕ) := [[0, 3, 4], [5, 7, 8], [11, 13, 15], [16, 13, 18], [21, 1, 15], [23, 24, 15], [0, 19, 10], [16, 8, 6], [26, 10, 17], [28, 19, 24], [28, 8, 20], [3, 9, 5], [13, 27, 19], [4, 20, 16], [29, 14, 13], [21, 29, 19], [18, 8, 22], [2, 29, 5]]
∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c →
  ∃ p : ℕ, p < (F.getD d []).length ∧ ∃ q : ℕ, q < (F.getD d []).length ∧
    (A ((F.getD d []).getD p 0 / 2) != ((F.getD d []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD d []).getD q 0 / 2) != ((F.getD d []).getD q 0 % 2 == 1)) := by
  refine deletion_sound
    [[0, 3, 4],
      [5, 7, 8],
      [11, 13, 15],
      [16, 13, 18],
      [21, 1, 15],
      [23, 24, 15],
      [0, 19, 10],
      [16, 8, 6],
      [26, 10, 17],
      [28, 19, 24],
      [28, 8, 20],
      [3, 9, 5],
      [13, 27, 19],
      [4, 20, 16],
      [29, 14, 13],
      [21, 29, 19],
      [18, 8, 22],
      [2, 29, 5]]
    [[false, true, false, false, false, true, false, false, true, false, true, true, false, true, true],
      [false, true, true, true, false, true, false, true, false, true, false, false, false, false, true],
      [false, true, true, false, false, true, true, true, true, true, false, false, false, false, true],
      [false, false, true, false, true, false, true, false, false, false, true, true, false, false, false],
      [true, false, false, true, true, false, true, true, false, true, true, false, true, false, false],
      [false, true, true, false, false, false, false, true, true, false, false, true, false, true, true],
      [false, false, true, false, true, false, true, true, false, true, false, false, true, false, false],
      [true, true, true, false, false, false, true, false, false, true, true, true, true, false, false],
      [true, true, false, false, false, false, true, true, true, true, false, false, false, false, true],
      [true, false, false, true, true, false, true, false, false, true, true, false, false, false, false],
      [true, true, true, false, false, true, true, false, true, true, false, true, true, false, false],
      [true, true, true, false, true, false, false, true, false, true, false, false, false, false, true],
      [true, true, false, false, false, false, true, true, true, true, false, false, false, true, true],
      [true, true, false, true, false, false, true, true, false, true, false, false, false, false, true],
      [true, true, false, false, false, true, true, false, true, true, false, true, false, false, true],
      [true, true, false, true, false, true, false, false, false, true, true, true, false, false, true],
      [true, true, false, false, false, false, true, true, true, false, false, false, false, true, true],
      [false, false, true, false, true, false, false, true, false, false, false, false, false, true, true]]
    ?_
  decide +kernel

