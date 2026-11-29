import PEqualNP.Co3566Pendant
import PEqualNP.Co3566LeafCover

namespace Co8499Pendant

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open CoAO3143Restriction CoChoice3456 Co3566LeafCover
open CoCompile3456 (Rows)

private theorem edge_value {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Rows n) : graphFun G ∅ b = true ↔ ∃ i j, G.Adj i j ∧ b i = true ∧ b j = true := by
  classical
  simp [graphFun]

theorem pendant_three {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (center leaf other : Fin n)
    (incident : G.Adj center leaf) (extra : G.Adj center other) (different : other ≠ leaf)
    (only : ∀ w, G.Adj leaf w → w = center)
    (remains : ∃ i j, (Co3566LeafCover.cut G center).Adj i j)
    (C : Circuit) (isAO : PEqualNP.TopForm.IsAO2 n C)
    (evaluates : circuitFun n C = graphFun G ∅) :
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧
      circuitFun n D = graphFun (Co3566LeafCover.cut G center) ∅ ∧ D.size + 3 ≤ C.size := by
  classical
  let H := Co3566LeafCover.cut G center
  let K : Wire (Rows n) := graphFun H ∅
  let A : Wire (Rows n) := fun b => decide (∃ v, G.Adj center v ∧ v ≠ leaf ∧ b v = true)
  let empty : Rows n := fun _ => false
  let one : Rows n := fun v => decide (v = other)
  let full : Rows n := fun _ => true
  have k_true (b : Rows n) : K b = true ↔ ∃ i j, H.Adj i j ∧ b i = true ∧ b j = true :=
    edge_value H b
  have a_true (b : Rows n) : A b = true ↔ ∃ v, G.Adj center v ∧ v ≠ leaf ∧ b v = true := by
    simp [A]
  have allOff : K empty = false := by
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨i, j, adj, hi, hj⟩ := (k_true empty).mp h
    simp [empty] at hi
  have noneOn : A empty = false := by
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨v, adj, ne, hv⟩ := (a_true empty).mp h
    simp [empty] at hv
  have oneOff : K one = false := by
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨i, j, adj, hi, hj⟩ := (k_true one).mp h
    exact adj.ne ((of_decide_eq_true hi).trans (of_decide_eq_true hj).symm)
  have oneOn : A one = true := (a_true one).mpr ⟨other, extra, different, by simp [one]⟩
  have allOn : K full = true := by
    obtain ⟨i, j, adj⟩ := remains
    exact (k_true full).mpr ⟨i, j, adj, rfl, rfl⟩
  have through (u : (Rows n × Bool) × Bool) :
      circuitFun n C (Co3566Pendant.assign center leaf u) = pendant K A u := by
    rw [evaluates]
    let b := Co3566Pendant.assign center leaf u
    have atCenter : b center = u.1.2 := by simp [b, Co3566Pendant.assign]
    have atLeaf : b leaf = u.2 := by simp [b, Co3566Pendant.assign, incident.ne.symm]
    have fixed {v : Fin n} (away : v ≠ center) (notLeaf : v ≠ leaf) :
        b v = u.1.1 v := by simp [b, Co3566Pendant.assign, away, notLeaf]
    have residualNotLeaf {i j : Fin n} (adj : H.Adj i j) : i ≠ leaf := by
      rintro rfl
      have h := cut_adj.mp adj
      exact h.2.2 (only j h.1)
    have addLeaf {v : Fin n} (adj : G.Adj center v) (value : b v = true) :
        A u.1.1 = true ∨ u.2 = true := by
      by_cases same : v = leaf
      · subst v
        exact Or.inr (atLeaf.symm.trans value)
      · exact Or.inl ((a_true _).mpr ⟨v, adj, same, (fixed adj.ne.symm same).symm.trans value⟩)
    change graphFun G ∅ b = pendant K A u
    apply Bool.eq_iff_iff.mpr
    rw [edge_value G]
    simp only [pendant, path, Bool.or_eq_true, Bool.and_eq_true, k_true]
    constructor
    · rintro ⟨i, j, adj, hi, hj⟩
      by_cases ic : i = center
      · subst i
        exact Or.inr ⟨atCenter.symm.trans hi, addLeaf adj hj⟩
      by_cases jc : j = center
      · subst j
        exact Or.inr ⟨atCenter.symm.trans hj, addLeaf adj.symm hi⟩
      have h : H.Adj i j := cut_adj.mpr ⟨adj, ic, jc⟩
      exact Or.inl ⟨i, j, h, (fixed ic (residualNotLeaf h)).symm.trans hi,
        (fixed jc (residualNotLeaf h.symm)).symm.trans hj⟩
    · rintro (⟨i, j, adj, hi, hj⟩ | ⟨hc, ha | hl⟩)
      · obtain ⟨ij, ic, jc⟩ := cut_adj.mp adj
        exact ⟨i, j, ij, (fixed ic (residualNotLeaf adj)).trans hi,
          (fixed jc (residualNotLeaf adj.symm)).trans hj⟩
      · obtain ⟨v, adj, diff, hv⟩ := (a_true _).mp ha
        exact ⟨center, v, adj, atCenter.trans hc, (fixed adj.ne.symm diff).trans hv⟩
      · exact ⟨center, leaf, incident, atCenter.trans hc, atLeaf.trans hl⟩
  exact Co3566Pendant.contract C isAO center leaf K A empty one full
    allOff noneOn oneOff oneOn allOn through

#print axioms pendant_three
end Co8499Pendant
