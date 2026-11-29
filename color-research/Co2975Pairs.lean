import PEqualNP.Defs

namespace Co2975Pairs

open Finset
open scoped BigOperators Classical

theorem light_bound {α : Type*} (all : Finset α) (occ : α → ℕ) (S : ℕ)
    (hS : 0 < S) (total : ∑ x ∈ all, occ x ≤ S * all.card) :
    all.card ≤ 2 * (all.filter (fun x => occ x ≤ 2 * S)).card := by
  let heavy := all.filter (fun x => ¬ occ x ≤ 2 * S)
  have part : (all.filter (fun x => occ x ≤ 2 * S)).card + heavy.card = all.card :=
    Finset.card_filter_add_card_filter_not (s := all) (fun x => occ x ≤ 2 * S)
  have cost : heavy.card * (2 * S) ≤ S * all.card := calc
    _ = ∑ _x ∈ heavy, 2 * S := by simp
    _ ≤ ∑ x ∈ heavy, occ x := Finset.sum_le_sum (fun x hx =>
      Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2))
    _ ≤ ∑ x ∈ all, occ x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := total
  have half : 2 * heavy.card ≤ all.card := by
    by_contra! bad
    have strict := Nat.mul_lt_mul_of_pos_right bad hS
    nlinarith only [strict, cost]
  omega

private theorem filter_count {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem pair_bound {α β : Type*} (N : ℕ) (light : Finset α)
    (blocks : α → Finset β) (near : α → Finset α)
    (large : N ≤ 2 * light.card)
    (nearBound : ∀ x ∈ light, 4 * (near x).card ≤ N)
    (covers : ∀ x ∈ light, ∀ y ∈ light, ¬ Disjoint (blocks x) (blocks y) → y ∈ near x) :
    N ^ 2 ≤ 8 * ((light ×ˢ light).filter
      (fun p => Disjoint (blocks p.1) (blocks p.2))).card := by
  let row := fun x => light.filter (fun y => Disjoint (blocks x) (blocks y))
  have each (x : α) (hx : x ∈ light) : N ≤ 4 * (row x).card := by
    let bad := light.filter (fun y => ¬ Disjoint (blocks x) (blocks y))
    have small : bad.card ≤ (near x).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyL, collide⟩ := Finset.mem_filter.mp hy
      exact covers x hx y hyL collide
    have part : (row x).card + bad.card = light.card :=
      Finset.card_filter_add_card_filter_not (s := light) (fun y => Disjoint (blocks x) (blocks y))
    have cap := nearBound x hx
    omega
  have aggregate : light.card * N ≤ 4 * (∑ x ∈ light, (row x).card) := calc
    _ = ∑ _x ∈ light, N := by simp
    _ ≤ ∑ x ∈ light, 4 * (row x).card := Finset.sum_le_sum each
    _ = _ := by rw [Finset.mul_sum]
  have pair_count : (∑ x ∈ light, (row x).card) =
      ((light ×ˢ light).filter (fun p => Disjoint (blocks p.1) (blocks p.2))).card := by
    rw [filter_count (light ×ˢ light), Finset.sum_product]
    exact Finset.sum_congr rfl (fun x _ => filter_count light (fun y => Disjoint (blocks x) (blocks y)))
  rw [← pair_count]
  have scaled := Nat.mul_le_mul_right N large
  nlinarith only [scaled, aggregate]

end Co2975Pairs
