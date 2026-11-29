import PEqualNP.Defs

namespace Co61163Padding

theorem exists_padding {n t : ℕ} (U R : Finset (Fin n))
    (hUR : U ⊆ R) (hR : R.card ≤ t + 1) (hU : 1 ≤ U.card) :
    ∃ A : Finset (Fin n), U ⊆ A ∧ A ∩ R = U ∧ A.card = max U.card (n - t) := by
  classical
  by_cases h : n - t ≤ U.card
  · exact ⟨U, fun _ hx => hx, Finset.inter_eq_left.mpr hUR, (max_eq_left h).symm⟩
  · have room : n - t - U.card ≤ ((Finset.univ : Finset (Fin n)) \ R).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ R)]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨D, hD, hsize⟩ := Finset.exists_subset_card_eq room
    have outside {x : Fin n} (hx : x ∈ D) : x ∉ R := (Finset.mem_sdiff.mp (hD hx)).2
    have disj : Disjoint U D := Finset.disjoint_left.mpr
      (fun _ hu hd => outside hd (hUR hu))
    refine ⟨U ∪ D, (fun _ hu => Finset.mem_union.mpr (Or.inl hu)), ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hd, hr⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp hd).elim id (fun hxD => (outside hxD hr).elim)
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hx), hUR hx⟩
    · have hle : U.card ≤ n - t := by omega
      rw [Finset.card_union_of_disjoint disj, hsize, max_eq_right hle]
      omega

end Co61163Padding
