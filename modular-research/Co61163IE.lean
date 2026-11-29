import PEqualNP.Defs

namespace Co61163IE

open scoped BigOperators Classical

private theorem count_filter {α : Type*} (W : Finset α) (p : α → Prop) [DecidablePred p] :
    ((W.filter p).card : ℤ) = ∑ x ∈ W, if p x then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem per_sample {β : Type*} [Fintype β] (B : Finset β) :
    (∑ S ∈ (Finset.univ : Finset β).powerset,
      if S ⊆ B then (-1 : ℤ) ^ S.card else 0) = (if B = ∅ then 1 else 0) := by
  have subsets : (Finset.univ : Finset β).powerset.filter (fun S => S ⊆ B) = B.powerset := by
    ext S
    simp
  rw [← Finset.sum_filter, subsets]
  by_cases empty : B = ∅
  · subst B
    simp
  · have nonzero : B.card ≠ 0 := by simpa using empty
    simpa [empty, zero_pow nonzero] using (Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) 1 B)

theorem card_clean_eq_inclusion_exclusion {α β : Type*} [Fintype β]
    (W : Finset α) (bad : α → Finset β) :
    ((W.filter (fun x => bad x = ∅)).card : ℤ) =
      ∑ S ∈ (Finset.univ : Finset β).powerset,
        (-1 : ℤ) ^ S.card * ((W.filter (fun x => S ⊆ bad x)).card : ℤ) := by
  calc
    _ = ∑ x ∈ W, if bad x = ∅ then (1 : ℤ) else 0 := count_filter W _
    _ = ∑ x ∈ W, ∑ S ∈ (Finset.univ : Finset β).powerset,
            if S ⊆ bad x then (-1 : ℤ) ^ S.card else 0 := by
        exact Finset.sum_congr rfl fun x _ => (per_sample (bad x)).symm
    _ = ∑ S ∈ (Finset.univ : Finset β).powerset, ∑ x ∈ W,
            if S ⊆ bad x then (-1 : ℤ) ^ S.card else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [count_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : S ⊆ bad x <;> simp [h]

end Co61163IE
