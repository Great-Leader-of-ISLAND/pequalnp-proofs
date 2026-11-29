import Mathlib
import PEqualNP.Defs

namespace Co3566LeafCover
open PEqualNP.MetaComplexity.CoverPromise

abbrev cut {n : Nat} (G : SimpleGraph (Fin n)) (z : Fin n) :=
  G.deleteEdges (G.incidenceSet z)

def cheaper {n : Nat} (G : SimpleGraph (Fin n)) (z : Fin n) : Prop :=
  ∃ S : Finset (Fin n), IsVertexCover (cut G z) S ∧
    ∀ T : Finset (Fin n), IsVertexCover G T → S.card < T.card

def best {n : Nat} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  IsVertexCover G T ∧ ∀ S : Finset (Fin n), IsVertexCover G S → T.card ≤ S.card

theorem cut_adj {n} {G : SimpleGraph (Fin n)} {z i j : Fin n} :
    (cut G z).Adj i j ↔ G.Adj i j ∧ i ≠ z ∧ j ≠ z := by
  rw [cut, SimpleGraph.deleteEdges_adj, SimpleGraph.mk'_mem_incidenceSet_iff]
  constructor
  · rintro ⟨ij,away⟩
    exact ⟨ij,fun e => away ⟨ij,Or.inl e.symm⟩,fun e => away ⟨ij,Or.inr e.symm⟩⟩
  · rintro ⟨ij,hi,hj⟩
    exact ⟨ij,fun e => e.2.elim (fun h => hi h.symm) (fun h => hj h.symm)⟩

theorem exists_best {n} (G : SimpleGraph (Fin n)) : ∃ T, best G T := by
  classical
  let attained (k : Nat) := ∃ T : Finset (Fin n), IsVertexCover G T ∧ T.card = k
  have all : IsVertexCover G Finset.univ := fun a _ _ => Or.inl (Finset.mem_univ a)
  have ex : ∃ k, attained k := ⟨_,Finset.univ,all,rfl⟩
  obtain ⟨T,cov,ct⟩ := Nat.find_spec ex
  refine ⟨T,cov,?_⟩
  intro S sc
  rw [ct]
  exact Nat.find_min' ex (show attained S.card from ⟨S,sc,rfl⟩)

theorem restrict_cover {n} {G : SimpleGraph (Fin n)} {z : Fin n}
    {S : Finset (Fin n)} (cov : IsVertexCover G S) : IsVertexCover (cut G z) S :=
  fun _ _ h => cov _ _ (cut_adj.mp h).1

theorem erase_quiet {n} {G : SimpleGraph (Fin n)} {z : Fin n} (quiet : ∀w, ¬G.Adj z w)
    {S : Finset (Fin n)} (cov : IsVertexCover G S) : IsVertexCover G (S.erase z) := by
  intro i j h
  have iz : i≠z := by rintro rfl; exact quiet _ h
  have jz : j≠z := by rintro rfl; exact quiet _ h.symm
  rcases cov i j h with a|b
  · exact Or.inl (Finset.mem_erase.mpr ⟨iz,a⟩)
  · exact Or.inr (Finset.mem_erase.mpr ⟨jz,b⟩)

theorem insert_cover {n} {G : SimpleGraph (Fin n)} {z : Fin n} {S : Finset (Fin n)}
    (cov : IsVertexCover (cut G z) S) : IsVertexCover G (insert z S) := by
  intro i j a
  by_cases iz : i=z
  · exact Or.inl (by simp [iz])
  by_cases jz : j=z
  · exact Or.inr (by simp [jz])
  rcases cov i j (cut_adj.mpr ⟨a,iz,jz⟩) with h|h
  · exact Or.inl (Finset.mem_insert_of_mem h)
  · exact Or.inr (Finset.mem_insert_of_mem h)

theorem trigger_iff {n} (G : SimpleGraph (Fin n)) (z : Fin n) :
    cheaper G z ↔ ∃ T, best G T ∧ z ∈ T := by
  constructor
  · rintro ⟨S,sc,strict⟩
    refine ⟨insert z S,⟨insert_cover sc,?_⟩,Finset.mem_insert_self _ _⟩
    intro T tc
    have below := strict T tc
    have size := Finset.card_insert_le z S
    omega
  · rintro ⟨T,⟨tc,minimal⟩,zt⟩
    have quiet (w) : ¬(cut G z).Adj z w := fun h => (cut_adj.mp h).2.1 rfl
    refine ⟨T.erase z,erase_quiet quiet (restrict_cover tc),?_⟩
    intro S sc
    have leq := minimal S sc
    have count := Finset.card_erase_add_one zt
    omega

theorem twin_lift {n} {G : SimpleGraph (Fin n)} {z p y : Fin n} (zp : G.Adj z p)
    (yp : G.Adj y p) (different : y≠z)
    (zonly : ∀w, G.Adj z w → w=p) (yonly : ∀w, G.Adj y w → w=p)
    (S : Finset (Fin n)) (covers : IsVertexCover (cut G z) S) :
    ∃ T, IsVertexCover G T ∧ T.card ≤ S.card := by
  have lift {T : Finset (Fin n)} (pt : p∈T)
      (stay : ∀ i∈S, i≠y → i∈T) : IsVertexCover G T := by
    intro i j ij
    by_cases ip : i=p
    · exact Or.inl (ip.symm ▸ pt)
    by_cases jp : j=p
    · exact Or.inr (jp.symm ▸ pt)
    have iz : i≠z := by rintro rfl; exact jp (zonly _ ij)
    have jz : j≠z := by rintro rfl; exact ip (zonly _ ij.symm)
    have iy : i≠y := by rintro rfl; exact jp (yonly _ ij)
    have jy : j≠y := by rintro rfl; exact ip (yonly _ ij.symm)
    rcases covers i j (cut_adj.mpr ⟨ij,iz,jz⟩) with hi|hj
    · exact Or.inl (stay i hi iy)
    · exact Or.inr (stay j hj jy)
  by_cases pin : p∈S
  · exact ⟨S,lift pin (fun _ hi _ => hi),le_rfl⟩
  have yin : y∈S := (covers y p (cut_adj.mpr ⟨yp,different,zp.ne.symm⟩)).resolve_right pin
  refine ⟨insert p (S.erase y),lift (Finset.mem_insert_self _ _)
    (fun _ hi iy => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨iy,hi⟩)),?_⟩
  have lim := Finset.card_insert_le p (S.erase y)
  have count := Finset.card_erase_add_one yin
  omega

theorem twin_not_cheaper {n} {G : SimpleGraph (Fin n)} {z p y : Fin n}
    (zp : G.Adj z p) (yp : G.Adj y p) (different : y≠z)
    (zonly : ∀w, G.Adj z w → w=p) (yonly : ∀w, G.Adj y w → w=p) : ¬cheaper G z := by
  rintro ⟨S,sc,strict⟩
  obtain ⟨T,tc,small⟩ := twin_lift zp yp different zonly yonly S sc
  exact (Nat.not_lt_of_ge small) (strict T tc)

theorem isolated_edge_cheaper {n} {G : SimpleGraph (Fin n)} {z p : Fin n}
    (zp : G.Adj z p) (ponly : ∀w, G.Adj p w → w=z) : cheaper G z := by
  obtain ⟨S,sc,minimal⟩ := exists_best (cut G z)
  refine ⟨S,sc,?_⟩
  intro T tc
  have zq (w) : ¬(cut G z).Adj z w := fun e => (cut_adj.mp e).2.1 rfl
  have pq (w) : ¬(cut G z).Adj p w :=
    fun e => (cut_adj.mp e).2.2 (ponly _ (cut_adj.mp e).1)
  rcases tc z p zp with hz|hp
  · have leq := minimal (T.erase z) (erase_quiet zq (restrict_cover tc))
    have count := Finset.card_erase_add_one hz
    omega
  · have leq := minimal (T.erase p) (erase_quiet pq (restrict_cover tc))
    have count := Finset.card_erase_add_one hp
    omega

#print axioms trigger_iff
#print axioms twin_not_cheaper
#print axioms isolated_edge_cheaper
end Co3566LeafCover
