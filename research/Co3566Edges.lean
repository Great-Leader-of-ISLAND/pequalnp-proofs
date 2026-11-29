import PEqualNP.Co3566LeafCover

namespace Co3566Edges
open SimpleGraph Co3566LeafCover

theorem card_eq {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card :=
  Set.ncard_eq_toFinset_card' G.edgeSet

theorem cut_card {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : Fin n)
    [DecidableRel (cut G z).Adj] :
    G.edgeFinset.card = (cut G z).edgeFinset.card + G.degree z := by
  classical
  have diff : (cut G z).edgeFinset = G.edgeFinset \ G.incidenceFinset z := by
    ext e
    simp only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_incidenceFinset,
      cut,SimpleGraph.edgeSet_deleteEdges,Set.mem_diff]
  rw [diff, ← G.card_incidenceFinset_eq_degree z]
  exact (Finset.card_sdiff_add_card_eq_card (G.incidenceFinset_subset z)).symm

private theorem choose {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e f : Sym2 (Fin n))
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (different : e≠f) :
    ∃ z,0<G.degree z ∧ ∃ a b,(cut G z).Adj a b := by
  induction e using Sym2.ind with
  | _ i j =>
    induction f using Sym2.ind with
    | _ a b =>
      have ij : G.Adj i j := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      have ab : G.Adj a b := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hf)
      by_cases ai : a=i
      · subst a
        have bj : b≠j := by rintro rfl; exact different rfl
        exact ⟨j,ij.degree_pos_right,i,b,cut_adj.mpr ⟨ab,ij.ne,bj⟩⟩
      by_cases bi : b=i
      · subst b
        have aj : a≠j := by
          rintro rfl
          exact different (by simp [Sym2.eq_iff])
        exact ⟨j,ij.degree_pos_right,a,i,cut_adj.mpr ⟨ab,aj,ij.ne⟩⟩
      exact ⟨i,ij.degree_pos_left,a,b,cut_adj.mpr ⟨ab,ai,bi⟩⟩

/-- Every graph with two distinct edges admits a positive-degree pivot
    disjoint from another edge. This does not require bipartiteness. -/
theorem pivot {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (many : 2≤G.edgeFinset.card) :
    ∃ z,0<G.degree z ∧ ∃ a b,(cut G z).Adj a b := by
  obtain ⟨e,he,f,hf,ne⟩ := Finset.one_lt_card.mp many
  exact choose G e f he hf ne

#print axioms cut_card
#print axioms pivot
end Co3566Edges
