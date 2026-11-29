import PEqualNP.Co61155Model

namespace Co61155Exact

open Co61155Model Finset

noncomputable def permSet {n : ℕ} (X : Board n) : Finset (Equiv.Perm (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun π => ∀ i, (i,π i) ∈ X)

@[simp] theorem mem_permSet {n : ℕ} (X : Board n) (p : Equiv.Perm (Fin n)) :
    p ∈ permSet X ↔ ∀ i, (i,p i) ∈ X := by
  simp only [permSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem perm_count {n : ℕ} (X : Board n) :
    (permSet X).card = (pieces X Finset.univ Finset.univ).card := by
  classical
  let S : Shore n := Finset.univ
  let all : ↥S ≃ Fin n :=
    ⟨Subtype.val,fun k => ⟨k,Finset.mem_univ k⟩,fun k => Subtype.ext rfl,fun _ => rfl⟩
  let f (p : Equiv.Perm (Fin n)) : Equiv.Perm ↥S := (all.trans p).trans all.symm
  let g (p : Equiv.Perm ↥S) : Equiv.Perm (Fin n) := (all.symm.trans p).trans all
  let chosen : ↥(permSet X) ≃ {e : ↥S ≃ ↥S // Fits X S S e} :=
    { toFun := fun p => ⟨f p.val,fun i => (mem_permSet X p.val).mp p.property i.val⟩
      invFun := fun p => ⟨g p.val,(mem_permSet X _).mpr (fun i => p.property (all.symm i))⟩
      left_inv := by intro p; apply Subtype.ext; apply Equiv.ext; intro i; rfl
      right_inv := by intro p; apply Subtype.ext; apply Equiv.ext; intro i; apply Subtype.ext; rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr (chosen.trans (graphEquiv X S S))

end Co61155Exact
