import PEqualNP.Defs

namespace PEqualNP.Outside.L_aux_9127713.Protocol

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

end PEqualNP.Outside.L_aux_9127713.Protocol

open PEqualNP.Outside.L_aux_9127713.Protocol in
theorem PEqualNP.Outside.L_aux_9127713 :
let F : List (List ℕ) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]]
∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c →
  ∃ p : ℕ, p < (F.getD d []).length ∧ ∃ q : ℕ, q < (F.getD d []).length ∧
    (A ((F.getD d []).getD p 0 / 2) != ((F.getD d []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD d []).getD q 0 / 2) != ((F.getD d []).getD q 0 % 2 == 1)) := by
  refine deletion_sound
    [[0, 2, 4],
      [6, 8, 10],
      [12, 14, 16],
      [18, 20, 22],
      [24, 26, 0],
      [28, 6, 30],
      [24, 32, 6],
      [28, 18, 34],
      [28, 36, 14],
      [38, 34, 40],
      [28, 42, 44],
      [4, 26, 36],
      [4, 32, 46],
      [2, 20, 16],
      [2, 30, 48],
      [4, 50, 52],
      [2, 54, 40],
      [4, 56, 42],
      [0, 42, 38],
      [58, 6, 54],
      [26, 22, 52],
      [58, 52, 38],
      [8, 14, 56],
      [8, 60, 16],
      [10, 22, 62],
      [10, 50, 42],
      [8, 34, 24],
      [10, 64, 0],
      [14, 60, 48],
      [12, 18, 66],
      [12, 36, 44],
      [14, 54, 24],
      [16, 56, 18],
      [16, 48, 0],
      [62, 68, 66],
      [40, 32, 42],
      [62, 18, 44],
      [60, 34, 4],
      [62, 52, 30],
      [40, 48, 36],
      [40, 64, 58],
      [32, 22, 28],
      [44, 30, 22],
      [68, 46, 30],
      [22, 50, 0],
      [20, 34, 26],
      [30, 54, 26],
      [36, 42, 34],
      [50, 64, 46],
      [48, 64, 62]]
    [[false, false, false, false, false, true, true, false, true, false, true, false, true, true, true, true, true, false, true, true, true, false, false, false, false, true, false, false, true, true, true, true, false, false, false],
      [false, false, true, false, false, false, true, false, true, false, true, true, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, true, true, false, true, true, true, false, false],
      [false, true, false, false, true, true, false, false, false, true, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, true],
      [false, false, true, false, true, true, true, false, true, false, false, false, false, true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true],
      [false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, false, true, false, true, false, true, true, true, false, false, false, true, true, true],
      [true, true, false, false, true, true, false, true, false, true, false, false, false, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, false, true, false, false, false, true, false],
      [true, true, false, false, true, false, true, true, false, true, false, false, false, true, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, true, true, true, false, false, false],
      [true, false, true, true, true, false, false, true, true, false, true, true, false, false, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, true, false, true, false],
      [false, false, true, true, true, false, true, false, true, true, false, true, true, true, false, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, true, false, true],
      [true, true, false, false, true, false, false, true, false, true, false, false, false, true, false, true, true, false, true, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false],
      [true, true, false, false, false, true, false, true, false, true, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, true, false, false, true, true, true, true, false, false, false],
      [true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, true, true, false, false, false, true, true, true, true, false, true, true, false, true, false, false, false, true, false],
      [false, true, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, true, true, true, false, true],
      [true, false, true, false, true, false, true, true, false, true, false, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true],
      [true, false, true, true, false, true, false, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false],
      [true, false, false, false, true, false, true, false, false, false, true, true, true, false, true, true, false, false, true, false, true, true, false, true, false, false, false, false, true, true, true, true, false, false, false],
      [false, false, true, false, false, true, false, true, true, true, false, false, false, true, false, true, true, true, false, true, false, false, true, false, true, true, false, false, false, true, false, false, false, true, false],
      [true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true, false],
      [false, false, true, false, false, true, false, true, true, true, false, false, false, true, false, true, true, true, false, false, true, false, true, false, true, true, false, false, false, true, false, false, false, true, false],
      [false, false, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, true, false, true],
      [true, false, false, false, true, false, true, false, false, true, true, false, true, false, true, true, true, false, true, true, true, false, false, false, false, true, false, true, true, false, true, true, false, false, false],
      [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, false],
      [false, true, true, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, true, true, false, false],
      [true, true, false, true, false, true, false, true, false, true, false, false, false, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, false, true, false, false, false, true, false],
      [true, true, false, true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, false, false, false, false, true, true, false],
      [true, true, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, true, true, false, false, true, true, true, false, true, true, true, true, false],
      [false, true, false, true, false, false, false, true, true, true, false, true, false, true, false, false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, true, true, true, false, true],
      [false, true, true, true, true, false, true, true, false, true, false, true, false, true, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, true, false, false, false],
      [false, true, true, true, true, false, true, false, true, false, false, true, true, true, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, true, true, false, false],
      [false, true, false, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, true, true, false, false, true, false, false, true, false, false, true, false, false, true, true, false, true],
      [false, true, true, true, false, false, false, true, true, true, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, true, true, false, false],
      [true, true, false, false, true, false, true, false, false, true, false, false, false, true, true, true, true, false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, false],
      [true, false, true, true, true, false, true, true, false, false, true, true, false, false, false, true, false, true, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, false],
      [false, true, true, true, false, false, true, true, false, true, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, true, true, false, false],
      [false, false, true, false, true, true, true, false, true, true, false, true, true, true, true, true, false, false, false, false, true, true, false, true, true, false, false, false, false, true, false, false, false, false, false],
      [false, false, true, true, false, true, true, false, true, false, false, true, true, false, true, false, false, true, false, true, false, false, true, true, true, false, true, true, true, false, false, false, true, true, false],
      [false, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, true, false],
      [false, true, false, false, true, false, false, true, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false],
      [false, false, true, false, true, false, true, false, true, true, false, true, true, true, true, false, false, false, false, true, true, true, false, false, true, false, false, true, false, false, false, false, true, false, true],
      [true, true, false, true, false, false, true, true, false, true, false, false, false, true, false, true, true, true, false, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false],
      [true, true, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, true, true, false, false, true, true, true, false, true, true, false, true, false],
      [true, true, false, true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, false, false, true, true, true, false, false, false],
      [true, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, true, false, false, false],
      [true, true, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, true, true, true, true, false],
      [false, false, true, false, true, true, true, true, false, true, true, false, true, true, true, true, false, false, false, false, true, true, false, true, true, false, false, false, false, true, false, true, false, false, false],
      [true, true, false, true, false, false, false, true, false, true, false, true, true, false, false, true, false, false, true, false, true, true, false, true, false, false, true, false, false, false, true, false, true, true, false],
      [true, true, false, true, false, false, true, false, false, false, true, true, true, false, true, false, false, false, true, false, true, true, false, true, false, false, true, false, true, false, true, true, false, false, false],
      [false, false, true, false, true, true, false, true, false, true, true, false, true, true, true, true, false, false, false, true, true, false, true, false, true, true, false, false, false, true, false, false, false, true, false],
      [false, false, true, false, true, true, true, false, true, true, false, true, true, true, true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, true],
      [true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false, true, false, false, true, true, false, true, true, true, false, false, true, false]]
    ?_
  decide +kernel

