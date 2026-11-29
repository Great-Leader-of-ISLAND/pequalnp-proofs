import PEqualNP.Co61163Complete
import PEqualNP.Co61163Grouping
import PEqualNP.Co61163IE
import PEqualNP.Co61163Modulo

namespace Co61163Expansion

open Finset Co61155Model Co61163Complete Co61163Modulo
open scoped BigOperators Classical

abbrev Minor (n : ℕ) := Shore n × Shore n

def indices {n : ℕ} (A B : Shore n) : Finset (Minor n) := A.powerset ×ˢ B.powerset

noncomputable def term {n : ℕ} (D : Board n) (s : ℕ) (p : Minor n) : ℤ :=
  if p.1.card = p.2.card then
    (-1 : ℤ)^p.1.card * ((s-p.1.card).factorial : ℤ) * ((pieces D p.1 p.2).card : ℤ)
  else 0

theorem expansion {n : ℕ} (D : Board n) {A B : Shore n} (same : A.card = B.card) :
    ((pieces (cleanBoard D) A B).card : ℤ) =
      ∑ p ∈ indices A B, term D A.card p := by
  classical
  let W : Finset (↥A ≃ ↥B) := univ
  let bad (e : ↥A ≃ ↥B) := graph A B e ∩ D
  have criterion (e : ↥A ≃ ↥B) : bad e = ∅ ↔ Fits (cleanBoard D) A B e := by
    constructor
    · intro h i
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro contrary
      have both : (i.val,(e i).val) ∈ bad e :=
        mem_inter.mpr ⟨(mem_graph e _).mpr ⟨i,rfl⟩,contrary⟩
      exact notMem_empty _ (h ▸ both)
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hg,hd⟩ := mem_inter.mp hq
      obtain ⟨i,rfl⟩ := (mem_graph e q).mp hg
      exact (mem_sdiff.mp (h i)).2 hd
  have count : (W.filter (fun e => bad e = ∅)).card = (pieces (cleanBoard D) A B).card := by
    let equiv := (Equiv.subtypeEquiv (Equiv.refl (↥A ≃ ↥B)) (p := fun e =>
        e ∈ W.filter (fun f => bad f = ∅)) (q := Fits (cleanBoard D) A B)
        (fun e => by simpa only [W,mem_filter,mem_univ,true_and,Equiv.refl_apply] using criterion e)).trans
      (graphEquiv (cleanBoard D) A B)
    simpa only [Fintype.card_coe] using Fintype.card_congr equiv
  have zero (S : Board n)
      (h : ∀ U ⊆ A, ∀ V ⊆ B, S ∉ pieces D U V) :
      (extensions D S A B).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨U,uA,V,vB,_,hs⟩ := exists_pieces_of_extensions e he
    exact h U uA V vB hs
  rw [← count]
  calc
    _ = ∑ S ∈ (univ : Board n).powerset,
        (-1 : ℤ)^S.card * ((extensions D S A B).card : ℤ) := by
      have agree (S : Board n) (d : DecidablePred (fun e => S ⊆ bad e)) :
          (@Finset.filter _ (fun e => S ⊆ bad e) d W) = extensions D S A B := by
        ext e
        simp only [mem_filter,W,mem_univ,true_and,mem_extensions,bad]
      let clean := W.filter (fun e => bad e = ∅)
      have agreeClean (d : DecidablePred (fun e => bad e = ∅)) :
          (@Finset.filter _ (fun e => bad e = ∅) d W) = clean := by
        ext e
        simp only [clean,mem_filter]
      have basic := Co61163IE.card_clean_eq_inclusion_exclusion W bad
      rw [agreeClean] at basic ⊢
      simpa only [agree] using basic
    _ = _ := by
      rw [indices,Finset.sum_product]
      exact Co61163Grouping.group_ie A B D (fun S => (extensions D S A B).card)
        (fun U uA V vB _ hS => extensions_card same uA vB hS) zero

theorem pieces_empty_of_support {n : ℕ} {D : Board n} {R C U V : Shore n}
    (hD : D ⊆ R ×ˢ C) (outside : ¬ (U ⊆ R ∧ V ⊆ C)) :
    pieces D U V = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨_,hSD,rows,cols⟩ := (mem_pieces D U V S).mp hS
  apply outside
  constructor
  · intro i hi
    obtain ⟨q,hq⟩ := card_eq_one.mp (rows i hi)
    have mem := mem_filter.mp (hq.symm ▸ mem_singleton_self q)
    exact mem.2 ▸ (mem_product.mp (hD (hSD mem.1))).1
  · intro j hj
    obtain ⟨q,hq⟩ := card_eq_one.mp (cols j hj)
    have mem := mem_filter.mp (hq.symm ▸ mem_singleton_self q)
    exact mem.2 ▸ (mem_product.mp (hD (hSD mem.1))).2

@[simp] theorem empty_piece_card {n : ℕ} (D : Board n) :
    (pieces D ∅ ∅).card = 1 := by
  classical
  have eq : pieces D ∅ ∅ = {∅} := by
    ext S
    simp [mem_pieces]
    rintro rfl
    exact empty_subset _
  rw [eq,card_singleton]

end Co61163Expansion
