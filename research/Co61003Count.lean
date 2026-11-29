import PEqualNP.Co61003Cone

namespace Co61003Cone

open PEqualNP.Library.LRAT.LinkN

def internalReads (M : Model) : Finset ℕ :=
  ((live M).toFinset.erase 6).image (fun j => 10 + j)

theorem used_wires (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) :
    (uses M).toFinset = raws M ∪ internalReads M := by
  ext w
  simp only [Finset.mem_union]
  constructor
  · intro h
    by_cases raw : w < 10
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, raw⟩)
    · obtain ⟨j, hj, operand⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      have bounds := reads_previous M valid form hj operand
      have jBound : j < 7 := ((live_iff M j).mp hj).1
      have early : w - 10 ≠ 6 := by omega
      exact Or.inr (Finset.mem_image.mpr ⟨w - 10,
        Finset.mem_erase.mpr ⟨early, List.mem_toFinset.mpr (bounds.2 (by omega))⟩, by omega⟩)
  · rintro (h | h)
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ne, inLive⟩ := Finset.mem_erase.mp hj
      have range : j < 7 := ((live_iff M j).mp (List.mem_toFinset.mp inLive)).1
      exact List.mem_toFinset.mpr (read_internal M valid form (List.mem_toFinset.mp inLive) (by omega))

theorem distinct_budget (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) :
    (raws M).card + (live M).length ≤ (uses M).toFinset.card + 1 := by
  have disjoint : Disjoint (raws M) (internalReads M) := by
    apply Finset.disjoint_left.mpr
    intro w hw h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hw).2
    omega
  rw [used_wires M valid form, Finset.card_union_of_disjoint disjoint]
  have imageCard : (internalReads M).card = ((live M).toFinset.erase 6).card := by
    unfold internalReads
    apply Finset.card_image_of_injective
    intro a b h
    change 10 + a = 10 + b at h
    omega
  have nodup : (live M).Nodup := by
    unfold live
    exact (List.nodup_range).filter _
  have small : (live M).toFinset ⊆ insert 6 ((live M).toFinset.erase 6) := by
    intro j hj
    by_cases same : j = 6
    · subst j
      simp
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same, hj⟩)
  have leq := (Finset.card_le_card small).trans (Finset.card_insert_le _ _)
  rw [List.toFinset_card_of_nodup nodup, ← imageCard] at leq
  omega

theorem size_and_reuse (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (rawBound : 6 ≤ (raws M).card) (hasNot : 1 ≤ notCount M)
    (hasReuse : (uses M).toFinset.card < (uses M).length) :
    (raws M).card = 6 ∧ (live M).length = 7 ∧ notCount M = 1 ∧
      (uses M).length = (uses M).toFinset.card + 1 := by
  have a := gate_budget M
  have b := read_sum M
  have c := distinct_budget M valid form
  omega

#print axioms used_wires
#print axioms size_and_reuse
end Co61003Cone
