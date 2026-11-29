import PEqualNP.Defs

namespace Co2975Colors

open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def pairs (L : Finset α) (blocks : α → Finset β) : Finset (α × α) :=
  (L ×ˢ L).filter fun p => Disjoint (blocks p.1) (blocks p.2)

def red (L : Finset α) (blocks : α → Finset β) (C : Finset β) : Finset α :=
  L.filter fun x => blocks x ⊆ C

def blue (L : Finset α) (blocks : α → Finset β) (C : Finset β) : Finset α :=
  L.filter fun x => Disjoint (blocks x) C

private theorem filtered_count {γ : Type*} (T : Finset γ) (P : γ → Prop) [DecidablePred P] :
    (T.filter P).card = ∑ a ∈ T, if P a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Color the first block red, the second blue, and vary every remaining color freely. -/
private theorem many_colorings (F X Y : Finset β) {K : ℕ} (hX : X ⊆ F) (hY : Y ⊆ F)
    (apart : Disjoint X Y) (size : (X ∪ Y).card ≤ K) :
    F.powerset.card ≤ 2 ^ K * (F.powerset.filter (fun C => X ⊆ C ∧ Disjoint Y C)).card := by
  classical
  let R := F \ (X ∪ Y)
  have sub : X ∪ Y ⊆ F := Finset.union_subset hX hY
  have cardR : R.card = F.card - (X ∪ Y).card := Finset.card_sdiff_of_subset sub
  have cardSum : F.card = (X ∪ Y).card + R.card := by
    have bound := Finset.card_le_card sub
    omega
  have recover (T : Finset β) (hT : T ⊆ R) : (X ∪ T) \ X = T := by
    ext b
    constructor
    · intro hb
      obtain ⟨inside,notX⟩ := Finset.mem_sdiff.mp hb
      exact (Finset.mem_union.mp inside).resolve_left notX
    · intro hb
      have unused := (Finset.mem_sdiff.mp (hT hb)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb,
        fun hx => unused (Finset.mem_union_left _ hx)⟩
  have many : R.powerset.card ≤
      (F.powerset.filter (fun C => X ⊆ C ∧ Disjoint Y C)).card := by
    apply Finset.card_le_card_of_injOn (fun T => X ∪ T)
    · intro T hT
      have inR := Finset.mem_powerset.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hX ?_),
        Finset.subset_union_left, Finset.disjoint_left.mpr ?_⟩
      · intro b hb
        exact (Finset.mem_sdiff.mp (inR hb)).1
      · intro b hy covered
        rcases Finset.mem_union.mp covered with hx | ht
        · exact Finset.disjoint_left.mp apart hx hy
        · exact (Finset.mem_sdiff.mp (inR ht)).2 (Finset.mem_union_right _ hy)
    · intro T hT U hU eq
      have undo := congrArg (fun C : Finset β => C \ X) eq
      exact (recover T (Finset.mem_powerset.mp hT)).symm.trans
        (undo.trans (recover U (Finset.mem_powerset.mp hU)))
  rw [Finset.card_powerset] at many ⊢
  calc
    2 ^ F.card = 2 ^ (X ∪ Y).card * 2 ^ R.card := by rw [cardSum, pow_add]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) size) many

private theorem pairs_at (L : Finset α) (blocks : α → Finset β) (C : Finset β) :
    (pairs L blocks).filter (fun p => blocks p.1 ⊆ C ∧ Disjoint (blocks p.2) C) =
      red L blocks C ×ˢ blue L blocks C := by
  ext p
  simp only [pairs, red, blue, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,inC,outC⟩
    exact ⟨⟨h₁,inC⟩,h₂,outC⟩
  · rintro ⟨⟨h₁,inC⟩,h₂,outC⟩
    exact ⟨⟨⟨h₁,h₂⟩,Finset.disjoint_left.mpr (fun {_} hx hy =>
      Finset.disjoint_left.mp outC hy (inC hx))⟩,inC,outC⟩

theorem exists_coloring (L : Finset α) (F : Finset β) (blocks : α → Finset β) (S : ℕ)
    (contained : ∀ x ∈ L, blocks x ⊆ F) (nonempty : ∀ x ∈ L, (blocks x).Nonempty)
    (small : ∀ x ∈ L, (blocks x).card ≤ 2 * S) :
    ∃ C ⊆ F, Disjoint (red L blocks C) (blue L blocks C) ∧
      (pairs L blocks).card ≤ 2 ^ (4 * S) * (red L blocks C).card * (blue L blocks C).card := by
  classical
  let E := pairs L blocks
  let T := F.powerset
  let k : ℕ := 2 ^ (4 * S)
  let fits (p : α × α) (C : Finset β) := blocks p.1 ⊆ C ∧ Disjoint (blocks p.2) C
  let score (C : Finset β) := (red L blocks C).card * (blue L blocks C).card
  have byPair (p : α × α) (hp : p ∈ E) :
      T.card ≤ k * (T.filter (fits p)).card := by
    obtain ⟨names,apart⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp names
    apply many_colorings F _ _ (contained _ h₁) (contained _ h₂) apart
    have bound := Finset.card_union_le (blocks p.1) (blocks p.2)
    have a := small _ h₁
    have b := small _ h₂
    omega
  have swap :
      (∑ p ∈ E, (T.filter (fits p)).card) = ∑ C ∈ T, score C := by
    calc
      _ = ∑ p ∈ E, ∑ C ∈ T, if fits p C then 1 else 0 :=
        Finset.sum_congr rfl fun p _ => filtered_count T (fits p)
      _ = ∑ C ∈ T, ∑ p ∈ E, if fits p C then 1 else 0 := Finset.sum_comm
      _ = ∑ C ∈ T, score C := by
        apply Finset.sum_congr rfl
        intro C _
        rw [← filtered_count E (fun p => fits p C)]
        change ((pairs L blocks).filter _).card = (red L blocks C).card * (blue L blocks C).card
        rw [pairs_at, Finset.card_product]
  have total : T.card * E.card ≤ k * ∑ C ∈ T, score C := by
    calc
      _ = ∑ _p ∈ E, T.card := by simp [nsmul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ p ∈ E, k * (T.filter (fits p)).card := Finset.sum_le_sum byPair
      _ = _ := by rw [← Finset.mul_sum, swap]
  have hasColor : T.Nonempty := ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset F)⟩
  have best : ∃ C ∈ T, E.card ≤ k * score C := by
    by_contra! failure
    have strict : (∑ C ∈ T, k * score C) < ∑ _C ∈ T, E.card :=
      Finset.sum_lt_sum_of_nonempty hasColor failure
    rw [← Finset.mul_sum] at strict
    have contradiction : k * (∑ C ∈ T, score C) < T.card * E.card := by
      simpa [nsmul_eq_mul] using strict
    exact (not_lt_of_ge total) contradiction
  obtain ⟨C,allowed,bound⟩ := best
  refine ⟨C,Finset.mem_powerset.mp allowed,Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    obtain ⟨name,covered⟩ := Finset.mem_filter.mp hx
    obtain ⟨b,member⟩ := nonempty x name
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2 member (covered member)
  · simpa only [E, k, score, Nat.mul_assoc] using bound

end Co2975Colors
