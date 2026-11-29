import PEqualNP.Co61163Algebra
import PEqualNP.Co61163Expansion
import PEqualNP.Co61163Padding

namespace Co61163Recover

open Finset Co61155Model Co61163Expansion Co61163Algebra Co61163Modulo Co61163Padding
open scoped BigOperators Classical

def modulus (n t M k : ℕ) : ℕ := M / Nat.gcd M (n-t-k).factorial

private theorem sum_mod {α : Type*} {M : ℤ} (S : Finset α) (f g : α → ℤ)
    (h : ∀ a ∈ S, Int.ModEq M (f a) (g a)) :
    Int.ModEq M (∑ a ∈ S, f a) (∑ a ∈ S, g a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Int.ModEq.refl _
  | @insert a s fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact (h a (mem_insert_self a s)).add (ih (fun b hb => h b (mem_insert_of_mem hb)))

private theorem term_mod {n t M s : ℕ} {D E : Board n} {p : Minor n}
    (hM : 0 < M) (hs : n-t ≤ s) (hp : p.1.card = p.2.card)
    (h : Nat.ModEq (modulus n t M p.1.card) (pieces D p.1 p.2).card (pieces E p.1 p.2).card) :
    Int.ModEq (M : ℤ) (term D s p) (term E s p) := by
  have dvd : (n-t-p.1.card).factorial ∣ (s-p.1.card).factorial :=
    Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hs _)
  simpa only [term,if_pos hp,Nat.cast_mul,mul_assoc] using
    (lift_signed hM dvd h ((-1 : ℤ)^p.1.card))

private theorem term_eq_outside {n s : ℕ} {D E : Board n} {R C : Shore n} {p : Minor n}
    (hD : D ⊆ R ×ˢ C) (hE : E ⊆ R ×ˢ C) (outside : ¬ (p.1 ⊆ R ∧ p.2 ⊆ C)) :
    term D s p = term E s p := by
  simp [term,pieces_empty_of_support hD outside,pieces_empty_of_support hE outside]

private theorem weighted_of_term {n t M : ℕ} {D E : Board n} {U V : Shore n}
    (hM : 0 < M) (same : U.card = V.card)
    (h : Int.ModEq (M : ℤ) (term D (max U.card (n-t)) (U,V))
      (term E (max U.card (n-t)) (U,V))) :
    Nat.ModEq (modulus n t M U.card) (pieces D U V).card (pieces E U V).card := by
  let k := U.card
  let c := (n-t-k).factorial
  let z : ℤ := (-1 : ℤ)^k
  have sub : max U.card (n-t) - U.card = n-t-U.card := by omega
  have signed : Int.ModEq (M : ℤ)
    (z * ((c * (pieces D U V).card : ℕ) : ℤ))
    (z * ((c * (pieces E U V).card : ℕ) : ℤ)) := by
    simpa only [term,if_pos same,sub,Nat.cast_mul,mul_assoc,k,c,z] using h
  have square : z*z = 1 := by
    change (-1 : ℤ)^k * (-1 : ℤ)^k = 1
    rw [← mul_pow]
    norm_num
  apply (weighted_iff hM).mp
  apply Int.natCast_modEq_iff.mp
  simpa only [← mul_assoc,square,one_mul] using signed.mul_left z

theorem clean_iff {n t M : ℕ} (hM : 0 < M) {D E : Board n} {R C : Shore n}
    (rBound : R.card ≤ t+1) (cBound : C.card ≤ t+1)
    (hD : D ⊆ R ×ˢ C) (hE : E ⊆ R ×ˢ C) :
    (∀ A B : Shore n, A.card = B.card → n-t ≤ A.card →
      Nat.ModEq M (pieces (cleanBoard D) A B).card (pieces (cleanBoard E) A B).card) ↔
    ∀ U ⊆ R, ∀ V ⊆ C, U.card = V.card →
      Nat.ModEq (modulus n t M U.card) (pieces D U V).card (pieces E U V).card := by
  classical
  constructor
  · intro all
    have induct : ∀ k : ℕ, ∀ U ⊆ R, ∀ V ⊆ C, U.card = k → U.card = V.card →
        Nat.ModEq (modulus n t M k) (pieces D U V).card (pieces E U V).card := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro U uR V vC uK same
        subst k
        by_cases empty : U.card = 0
        · have uEmpty := card_eq_zero.mp empty
          have vEmpty := card_eq_zero.mp (same.symm.trans empty)
          simp [uEmpty,vEmpty,Nat.ModEq]
        · obtain ⟨A,uA,cutR,sizeA⟩ := exists_padding (t := t) U R uR rBound (by omega)
          obtain ⟨B,vB,cutC,sizeB⟩ := exists_padding (t := t) V C vC cBound (by omega)
          have sameAB : A.card = B.card := by rw [sizeA,sizeB,same]
          have room : n-t ≤ A.card := by rw [sizeA]; exact le_max_right _ _
          have clean := Int.natCast_modEq_iff.mpr (all A B sameAB room)
          rw [expansion D sameAB,expansion E sameAB] at clean
          let S := indices A B
          let p : Minor n := (U,V)
          have member : p ∈ S := mem_product.mpr ⟨mem_powerset.mpr uA,mem_powerset.mpr vB⟩
          have rem : Int.ModEq (M : ℤ)
              (∑ q ∈ S.erase p, term D A.card q) (∑ q ∈ S.erase p, term E A.card q) := by
            apply sum_mod
            intro q hq
            have ⟨qNe,qIn⟩ := mem_erase.mp hq
            have qs := mem_product.mp qIn
            by_cases support : q.1 ⊆ R ∧ q.2 ⊆ C
            · by_cases eq : q.1.card = q.2.card
              · have left : q.1 ⊆ U := by
                  rw [← cutR]
                  exact fun _ h => mem_inter.mpr ⟨mem_powerset.mp qs.1 h,support.1 h⟩
                have right : q.2 ⊆ V := by
                  rw [← cutC]
                  exact fun _ h => mem_inter.mpr ⟨mem_powerset.mp qs.2 h,support.2 h⟩
                have smaller : q.1.card < U.card := by
                  by_contra h
                  have equal : q.1.card = U.card := Nat.le_antisymm (card_le_card left) (by omega)
                  have eqL := eq_of_subset_of_card_le left equal.ge
                  have eqR := eq_of_subset_of_card_le right (by omega)
                  exact qNe (Prod.ext eqL eqR)
                exact term_mod hM room eq (ih q.1.card smaller q.1 support.1 q.2 support.2 rfl eq)
              · simp [term,eq,Int.ModEq]
            · rw [term_eq_outside hD hE support] <;> rfl
          have sumD := sum_erase_add S (fun q => term D A.card q) member
          have sumE := sum_erase_add S (fun q => term E A.card q) member
          change Int.ModEq (M : ℤ) (∑ q ∈ S, term D A.card q) (∑ q ∈ S, term E A.card q) at clean
          rw [← sumD,← sumE] at clean
          have target := rem.add_left_cancel clean
          rw [sizeA] at target
          exact weighted_of_term (t := t) hM same target
    intro U uR V vC eq
    exact induct U.card U uR V vC rfl eq
  · intro sub A B same room
    apply Int.natCast_modEq_iff.mp
    rw [expansion D same,expansion E same]
    apply sum_mod
    intro p _
    by_cases support : p.1 ⊆ R ∧ p.2 ⊆ C
    · by_cases eq : p.1.card = p.2.card
      · exact term_mod hM room eq (sub p.1 support.1 p.2 support.2 eq)
      · simp [term,eq,Int.ModEq]
    · rw [term_eq_outside hD hE support] <;> rfl

end Co61163Recover
