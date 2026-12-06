import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26421 :
(let N : List (List ℕ) := [[2, 3], [2, 7], [3, 4, 7], [1, 2, 4, 5, 6, 7], [0, 3, 5], [0, 2, 3], [1, 2, 4, 5], [0, 4]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  have certify : ∀ (G : List (List ℕ)) (f : ℕ → ℕ) (S : List ℕ) (a : ℕ),
      a ∈ S → (∀ v ∈ S, f v ∈ S) → (∀ v ∈ S, f v ∈ G.getD v []) →
      (∀ i, f^[i] a ∈ S) ∧ (∀ i, f^[i + 1] a ∈ G.getD (f^[i] a) []) := by
    intro G f S a initial closed step
    have stays : ∀ i, f^[i] a ∈ S := by
      intro i
      induction i with
      | zero => simpa using initial
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact closed _ ih
    refine ⟨stays, ?_⟩
    intro i
    rw [Function.iterate_succ_apply']
    exact step _ (stays i)
  have p_facts := certify [[2, 3], [2, 7], [3, 4, 7], [1, 2, 4, 5, 6, 7], [0, 3, 5], [0, 2, 3], [1, 2, 4, 5], [0, 4]] (fun v : ℕ => if v = 0 then 3 else if v = 3 then 7 else if v = 7 then 0 else 0) [0, 3, 7] 0
    (by decide) (by decide) (by decide)
  have q_facts := certify [[2, 3], [2, 7], [3, 4, 7], [1, 2, 4, 5, 6, 7], [0, 3, 5], [0, 2, 3], [1, 2, 4, 5], [0, 4]] (fun v : ℕ => if v = 1 then 2 else if v = 2 then 4 else if v = 4 then 5 else if v = 5 then 2 else 0) [1, 2, 4, 5] 1
    (by decide) (by decide) (by decide)
  have separate : ∀ v ∈ ([0, 3, 7] : List ℕ), v ∉ ([1, 2, 4, 5] : List ℕ) := by decide
  refine ⟨fun i => (fun v : ℕ => if v = 0 then 3 else if v = 3 then 7 else if v = 7 then 0 else 0)^[i] 0, fun i => (fun v : ℕ => if v = 1 then 2 else if v = 2 then 4 else if v = 4 then 5 else if v = 5 then 2 else 0)^[i] 1, rfl, rfl, ?_, ?_⟩
  · exact fun i => ⟨p_facts.2 i, q_facts.2 i⟩
  · intro i j equal
    have hp := p_facts.1 i
    change (fun v : ℕ => if v = 0 then 3 else if v = 3 then 7 else if v = 7 then 0 else 0)^[i] 0 = (fun v : ℕ => if v = 1 then 2 else if v = 2 then 4 else if v = 4 then 5 else if v = 5 then 2 else 0)^[j] 1 at equal
    rw [equal] at hp
    exact separate _ hp (q_facts.1 j)
