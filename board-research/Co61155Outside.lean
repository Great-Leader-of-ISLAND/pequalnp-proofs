import PEqualNP.Defs

namespace Co61155Outside

variable {α : Type*} [DecidableEq α]

private def partitionEquiv (S P : Finset α) (sub : P ⊆ S) :
    ↥S ≃ (↥P ⊕ ↥(S \ P)) where
  toFun x := if h : x.val ∈ P then Sum.inl ⟨x.val, h⟩
    else Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
  invFun := Sum.elim (fun x => ⟨x.val, sub x.property⟩)
    (fun x => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
  left_inv x := by
    by_cases h : x.val ∈ P <;> simp [h]
  right_inv x := by
    rcases x with x | x
    · simp [x.property]
    · have h : x.val ∉ P := (Finset.mem_sdiff.mp x.property).2
      simp [h]

/-- Restrictive remaining rows are paired with distinct columns outside B.
The remaining two sets have equal cardinality and can be paired arbitrarily. -/
theorem exists_outside {n : ℕ} (A B U V : Finset (Fin n)) (uA : U ⊆ A) (vB : V ⊆ B)
    (same : U.card = V.card) (room : A.card + B.card - n ≤ U.card) :
    ∃ e : ↥((Finset.univ : Finset (Fin n)) \ U) ≃
          ↥((Finset.univ : Finset (Fin n)) \ V),
      ∀ i, ¬ (i.val ∈ A ∧ (e i).val ∈ B) := by
  classical
  let S := (Finset.univ : Finset (Fin n)) \ U
  let T := (Finset.univ : Finset (Fin n)) \ V
  let P := A \ U
  have complement_card (X : Finset (Fin n)) :
      ((Finset.univ : Finset (Fin n)) \ X).card = n - X.card := by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ X)]
  have available : P.card ≤ ((Finset.univ : Finset (Fin n)) \ B).card := by
    change (A \ U).card ≤ _
    rw [Finset.card_sdiff_of_subset uA, complement_card]
    have bBound : B.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ B)
    omega
  obtain ⟨Q, qSub, qCard⟩ := Finset.exists_subset_card_eq available
  have pS : P ⊆ S := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have qT : Q ⊆ T := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp (qSub hx)).2 (vB h)⟩
  have total : S.card = T.card := by
    change (Finset.univ \ U).card = (Finset.univ \ V).card
    rw [complement_card, complement_card, same]
  have residual : (S \ P).card = (T \ Q).card := by
    rw [Finset.card_sdiff_of_subset pS, Finset.card_sdiff_of_subset qT, total, qCard]
  let first : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simpa using qCard.symm)
  let rest : ↥(S \ P) ≃ ↥(T \ Q) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact residual)
  let e := (partitionEquiv S P pS).trans
    ((Equiv.sumCongr first rest).trans (partitionEquiv T Q qT).symm)
  refine ⟨e, ?_⟩
  intro i h
  have hr : i.val ∈ P := Finset.mem_sdiff.mpr ⟨h.1, (Finset.mem_sdiff.mp i.property).2⟩
  have fromLeft : partitionEquiv S P pS i = Sum.inl ⟨i.val, hr⟩ := by
    simp [partitionEquiv, hr]
  have intoQ : (e i).val ∈ Q := by
    change ((partitionEquiv T Q qT).symm
      (Equiv.sumCongr first rest (partitionEquiv S P pS i))).val ∈ Q
    rw [fromLeft]
    exact (first ⟨i.val, hr⟩).property
  exact (Finset.mem_sdiff.mp (qSub intoQ)).2 h.2

end Co61155Outside
