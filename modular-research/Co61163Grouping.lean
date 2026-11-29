import PEqualNP.Co61155Model

namespace Co61163Grouping

open Co61155Model
open scoped BigOperators

theorem piece_data {n : ℕ} {D S : Board n} {U V : Shore n}
    (h : S ∈ pieces D U V) :
    S.image Prod.fst = U ∧ S.image Prod.snd = V ∧ S.card = U.card ∧ U.card = V.card := by
  classical
  obtain ⟨grid, _, rows, cols⟩ := (mem_pieces D U V S).mp h
  obtain ⟨e, rfl⟩ := graph_realize grid rows cols
  have entry (i : ↥U) : (i.val, (e i).val) ∈ graph U V e := (mem_graph e _).mpr ⟨i,rfl⟩
  constructor
  · ext x
    constructor
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (graph_grid e hz)).1
    · intro hx
      exact Finset.mem_image.mpr ⟨_,entry ⟨x,hx⟩,rfl⟩
  constructor
  · ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (graph_grid e hz)).2
    · intro hy
      refine Finset.mem_image.mpr ⟨_,entry (e.symm ⟨y,hy⟩),?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  exact ⟨by simp [graph], by simpa using Fintype.card_congr e⟩

theorem group_ie {n : ℕ} (A B : Shore n) (D : Board n) (coeff : Board n → ℕ)
    (inside : ∀ U ⊆ A, ∀ V ⊆ B, ∀ S ∈ pieces D U V,
      coeff S = (A.card - U.card).factorial)
    (outside : ∀ S, (∀ U ⊆ A, ∀ V ⊆ B, S ∉ pieces D U V) → coeff S = 0) :
    (∑ S ∈ (Finset.univ : Board n).powerset, (-1 : ℤ) ^ S.card * (coeff S : ℤ)) =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset, if U.card = V.card then
        (-1 : ℤ) ^ U.card * ((A.card - U.card).factorial : ℤ) * ((pieces D U V).card : ℤ)
      else 0 := by
  classical
  let Q := A.powerset ×ˢ B.powerset
  let boards := (Finset.univ : Board n).powerset
  let mass (S : Board n) : ℤ := (-1) ^ S.card * (coeff S : ℤ)
  let pick (S : Board n) (p : Shore n × Shore n) : ℤ :=
    if S ∈ pieces D p.1 p.2 then mass S else 0
  let weight (U V : Shore n) : ℤ := if U.card = V.card then
    (-1) ^ U.card * ((A.card - U.card).factorial : ℤ) * ((pieces D U V).card : ℤ) else 0
  have uniqueGroup (S : Board n) : mass S = ∑ p ∈ Q, pick S p := by
    by_cases existsGroup : ∃ p ∈ Q, S ∈ pieces D p.1 p.2
    · obtain ⟨p, hp, member⟩ := existsGroup
      have dataP := piece_data member
      have other (q : Shore n × Shore n) (_hq : q ∈ Q) (different : q ≠ p) : pick S q = 0 := by
        apply if_neg
        intro h
        have dataQ := piece_data h
        exact different (Prod.ext (dataQ.1.symm.trans dataP.1) (dataQ.2.1.symm.trans dataP.2.1))
      rw [Finset.sum_eq_single p other (fun h => (h hp).elim)]
      simp only [pick, if_pos member]
    · have zero : coeff S = 0 := outside S (by
        intro U hU V hV member
        exact existsGroup ⟨(U,V), Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr hU, Finset.mem_powerset.mpr hV⟩, member⟩)
      simp [pick, mass, zero]
  have fiber (U V : Shore n) (hU : U ⊆ A) (hV : V ⊆ B) :
      (∑ S ∈ boards, pick S (U,V)) = weight U V := by
    have filtered : boards.filter (fun S => S ∈ pieces D U V) = pieces D U V := by
      ext S
      simp [boards]
    change (∑ S ∈ boards, if S ∈ pieces D U V then mass S else 0) = weight U V
    rw [← Finset.sum_filter, filtered]
    by_cases same : U.card = V.card
    · simp only [weight, if_pos same]
      calc
        (∑ S ∈ pieces D U V, mass S) = ∑ _S ∈ pieces D U V,
            ((-1 : ℤ) ^ U.card * ((A.card - U.card).factorial : ℤ)) := by
          refine Finset.sum_congr rfl fun S member => ?_
          simp only [mass, (piece_data member).2.2.1, inside U hU V hV S member]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · have empty : pieces D U V = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S member
        exact same (piece_data member).2.2.2
      simp [empty, weight, same]
  calc
    _ = ∑ S ∈ boards, ∑ p ∈ Q, pick S p := Finset.sum_congr rfl fun S _ => uniqueGroup S
    _ = ∑ p ∈ Q, ∑ S ∈ boards, pick S p := Finset.sum_comm
    _ = ∑ p ∈ Q, weight p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
      exact fiber p.1 p.2 (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)
    _ = _ := Finset.sum_product' A.powerset B.powerset weight

end Co61163Grouping
