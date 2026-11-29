import PEqualNP.Co3566Edges
import PEqualNP.Co3566Upper
import PEqualNP.Outside.L_meta_3525

namespace Co8499Forest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.MetaComplexity.CoverPromise
open Co3566LeafCover

/-- The price required by the pendant deletion is paid at any such center in a forest. -/
theorem forest_pendant {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (center leaf : Fin n)
    (acyclic : G.IsAcyclic) (incident : G.Adj center leaf)
    (only : ∀ w, G.Adj leaf w → w = center)
    (nonempty : ∃ i j, (cut G center).Adj i j)
    (C : Circuit) (isAO : PEqualNP.TopForm.IsAO2 n C)
    (evaluates : circuitFun n C = graphFun G ∅) :
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧
      circuitFun n D = graphFun (cut G center) ∅ ∧
      D.size + G.degree center + 1 ≤ C.size := by
  classical
  let H := cut G center
  obtain ⟨S, smin⟩ := exists_best H
  obtain ⟨T, tmin⟩ := exists_best G
  obtain ⟨U, covers, strict⟩ := isolated_edge_cheaper incident only
  have saving : S.card + 1 ≤ T.card := by
    have hsu := smin.2 U covers
    have hut := strict T tmin.1
    omega
  obtain ⟨D, dao, dval, upper⟩ := Co3566Upper.upper H S smin.1 nonempty
  have mono : Monotone2 C := by
    intro g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using isAO.1 g hg,
      (isAO.2.2 g hg).le⟩
  have correct (b : Fin n → Bool) :
      C.eval (List.ofFn b) = true ↔ ∃ i j, G.Adj i j ∧ b i = true ∧ b j = true := by
    change circuitFun n C b = true ↔ _
    rw [evaluates]
    simp [graphFun]
  have lower := PEqualNP.Outside.L_meta_3525 n T.card G C acyclic tmin.2 mono correct
  have split := Co3566Edges.cut_card G center
  have hasEdge : 0 < H.edgeFinset.card := by
    obtain ⟨i, j, adj⟩ := nonempty
    exact Finset.card_pos.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr adj)⟩
  rw [Co3566Edges.card_eq G] at lower
  rw [Co3566Edges.card_eq H] at upper
  change G.edgeFinset.card = H.edgeFinset.card + G.degree center at split
  exact ⟨D, dao, dval, by omega⟩

#print axioms forest_pendant
end Co8499Forest
