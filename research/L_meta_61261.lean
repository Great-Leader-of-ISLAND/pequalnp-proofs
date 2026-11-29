import PEqualNP.Defs

namespace CoSideFiveHelpers61261

abbrev Gate (τ : Type*) := Set τ × Set τ × Bool

def value {τ : Type*} (g : Gate τ) : Set τ :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step {τ : Type*} (A : Set (Set τ)) (g : Gate τ) : Set (Set τ) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = value g}

def sides {α β : Type*} : Set (Set (α × β)) :=
  {t | (∃ a : Set α, t = {p | p.1 ∈ a}) ∨ (∃ b : Set β, t = {p | p.2 ∈ b})}

end CoSideFiveHelpers61261

namespace CoSideFiveFrontier61261

open CoSideFiveHelpers61261

abbrev Respects {τ : Type*} (A : Finset (Set τ)) (p q : τ) : Prop :=
  ∀ t ∈ A, p ∈ t → q ∈ t

private theorem value_mono {τ : Type*} (g : Gate τ) (p q : τ)
    (hl : p ∈ g.1 → q ∈ g.1) (hr : p ∈ g.2.1 → q ∈ g.2.1) :
    p ∈ value g → q ∈ value g := by
  rcases g with ⟨a, b, flip⟩
  cases flip with
  | false =>
    change (p ∈ a ∨ p ∈ b) → q ∈ a ∨ q ∈ b
    exact fun hp => hp.elim (fun h => Or.inl (hl h)) (fun h => Or.inr (hr h))
  | true =>
    change (p ∈ a ∧ p ∈ b) → q ∈ a ∧ q ∈ b
    exact fun hp => ⟨hl hp.1, hr hp.2⟩

private theorem peel {τ : Type*} (g : Gate τ) (A : Set (Set τ)) (U : Finset (Set τ))
    (available : ∀ t ∈ U, t ∈ step A g) :
    ∃ T : Finset (Set τ), T.card ≤ U.card + 1 ∧ (∀ t ∈ T, t ∈ A) ∧
      ∀ p q, Respects T p q → Respects U p q := by
  classical
  by_cases old : ∀ t ∈ U, t ∈ A
  · exact ⟨U, by omega, old, fun _ _ h => h⟩
  push_neg at old
  obtain ⟨t, ht, hnot⟩ := old
  have hstep : t ∈ A ∨ g.1 ∈ A ∧ g.2.1 ∈ A ∧ t = value g := available t ht
  obtain ⟨hl, hr, eqv⟩ := hstep.resolve_left hnot
  have used : value g ∈ U := eqv ▸ ht
  let rest := U.erase (value g)
  let T := insert g.1 (insert g.2.1 rest)
  have in_rest {s : Set τ} (hs : s ∈ rest) : s ∈ A := by
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hs
    have h : s ∈ A ∨ g.1 ∈ A ∧ g.2.1 ∈ A ∧ s = value g := available s hin
    exact h.elim id (fun h' => (hne h'.2.2).elim)
  have rest_sub {s : Set τ} (hs : s ∈ rest) : s ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
  refine ⟨T, ?_, ?_, ?_⟩
  · have h₀ : rest.card + 1 = U.card := Finset.card_erase_add_one used
    have h₁ := Finset.card_insert_le g.2.1 rest
    have h₂ : T.card ≤ (insert g.2.1 rest).card + 1 := Finset.card_insert_le _ _
    omega
  · intro s hs
    rcases Finset.mem_insert.mp hs with h | hs
    · simpa only [h] using hl
    rcases Finset.mem_insert.mp hs with h | hs
    · simpa only [h] using hr
    · exact in_rest hs
  · intro p q respects s hs
    by_cases hv : s = value g
    · subst s
      exact value_mono g p q (respects g.1 (by simp [T]))
        (respects g.2.1 (by simp [T]))
    · exact respects s (rest_sub (Finset.mem_erase.mpr ⟨hv, hs⟩))

theorem frontier_many {τ : Type*} (gs : List (Gate τ)) (A : Set (Set τ))
    (D : Finset (Set τ)) (available : ∀ t ∈ D, t ∈ gs.foldl step A) :
    ∃ T : Finset (Set τ), T.card ≤ D.card + gs.length ∧ (∀ t ∈ T, t ∈ A) ∧
      ∀ p q, Respects T p q → Respects D p q := by
  induction gs generalizing A with
  | nil => exact ⟨D, by simp, available, fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U, hcard, hin, hmono⟩ := ih (A := step A g) available
    obtain ⟨T, ht, hold, hmono'⟩ := peel g A U hin
    refine ⟨T, ?_, hold, fun p q h => hmono p q (hmono' p q h)⟩
    simp only [List.length_cons]
    omega

theorem frontier {τ : Type*} (gs : List (Gate τ)) (A : Set (Set τ)) (z : Set τ)
    (hz : z ∈ gs.foldl step A) :
    ∃ T : Finset (Set τ), T.card ≤ gs.length + 1 ∧ (∀ t ∈ T, t ∈ A) ∧
      ∀ p q, Respects T p q → p ∈ z → q ∈ z := by
  classical
  have available : ∀ t ∈ ({z} : Finset (Set τ)), t ∈ gs.foldl step A := by
    intro t ht
    simpa only [Finset.mem_singleton.mp ht] using hz
  obtain ⟨T, hc, ha, hm⟩ := frontier_many gs A {z} available
  refine ⟨T, ?_, ha, fun p q h => hm p q h z (by simp)⟩
  simpa only [Finset.card_singleton, Nat.add_comm] using hc

end CoSideFiveFrontier61261

namespace CoSideFiveCodes61261

def codeLe {n : Nat} (a b : Fin n → Bool) : Prop :=
  ∀ i, a i = true → b i = true

instance {n : Nat} (a b : Fin n → Bool) : Decidable (codeLe a b) :=
  inferInstanceAs (Decidable (∀ i, a i = true → b i = true))

private def incomparable (v : Fin 3 → Bool) : Finset (Fin 3 → Bool) :=
  Finset.univ.filter fun w => ¬ codeLe w v ∧ ¬ codeLe v w

private theorem incomparable_card :
    ∀ v : Fin 3 → Bool, (incomparable v).card ≤ 3 := by
  decide +kernel

theorem separated (c : Fin 5 → Fin 3 → Bool) (center : Fin 5)
    (hinj : Function.Injective c)
    (hincomp : ∀ x, x ≠ center →
      ¬ (∀ i, c x i = true → c center i = true) ∧
      ¬ (∀ i, c center i = true → c x i = true)) : False := by
  classical
  let s := (Finset.univ : Finset (Fin 5)).erase center
  have hsub : s.image c ⊆ incomparable (c center) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hincomp x (Finset.mem_erase.mp hx).1⟩
  have hsmall := (Finset.card_le_card hsub).trans (incomparable_card _)
  rw [Finset.card_image_of_injective _ hinj] at hsmall
  have hs : s.card = 4 := by simp [s]
  omega

def T (r j : Fin 5) : Bool := (29793345 : Nat).testBit (5 * r.val + j.val)

private theorem transfer (f : Fin 5 → Fin 5 → Bool) (center : Fin 5)
    (c : Fin 5 → Fin 3 → Bool)
    (sound : ∀ x y, codeLe (c x) (c y) → codeLe (f x) (f y))
    (dist : ∀ x y : Fin 5, x ≠ y → ∃ j, f x j ≠ f y j)
    (apart : ∀ x : Fin 5, x ≠ center →
      ¬ codeLe (f x) (f center) ∧ ¬ codeLe (f center) (f x)) : False := by
  apply separated c center
  · intro x y hxy
    by_contra hne
    obtain ⟨j, hj⟩ := dist x y hne
    have h₁ := sound x y (fun i hi => by simpa only [hxy] using hi) j
    have h₂ := sound y x (fun i hi => by simpa only [hxy] using hi) j
    cases hx : f x j <;> cases hy : f y j <;> simp_all
  · intro x hx
    exact ⟨fun h => (apart x hx).1 (sound x center h),
      fun h => (apart x hx).2 (sound center x h)⟩

theorem targetRows (c : Fin 5 → Fin 3 → Bool)
    (h : ∀ x y, codeLe (c x) (c y) → ∀ j, T x j = true → T y j = true) :
    False := by
  exact transfer T 4 c h (by decide +kernel) (by decide +kernel)

theorem targetCols (c : Fin 5 → Fin 3 → Bool)
    (h : ∀ x y, codeLe (c x) (c y) → ∀ j, T j x = true → T j y = true) :
    False := by
  exact transfer (fun x j => T j x) 0 c h (by decide +kernel) (by decide +kernel)

end CoSideFiveCodes61261

namespace CoSideFiveLower61261

open CoSideFiveHelpers61261 CoSideFiveFrontier61261 CoSideFiveCodes61261

abbrev V := Fin 5
abbrev Cell := V × V
abbrev Atom := Set Cell

def target : Atom := {p | T p.1 p.2 = true}

def IsRow (z : Atom) : Prop := ∃ a : Set V, z = {p | p.1 ∈ a}

def IsCol (z : Atom) : Prop := ∃ a : Set V, z = {p | p.2 ∈ a}

theorem axis_card (A F : Finset Atom) (place : V → V → Cell)
    (hAxis : ∀ z ∈ F, ∀ r j, place r j ∈ z ↔ place r 0 ∈ z)
    (hOther : ∀ z ∈ A, z ∉ F → ∀ r s j, place r j ∈ z ↔ place s j ∈ z)
    (hTarget : ∀ p q, Respects A p q → p ∈ target → q ∈ target)
    (impossible : ∀ c : V → Fin 3 → Bool,
      (∀ r s, codeLe (c r) (c s) → ∀ j, place r j ∈ target → place s j ∈ target) → False) :
    4 ≤ F.card := by
  classical
  by_contra hsmall
  have h3 : F.card ≤ 3 := by omega
  let rank : {z : Atom // z ∈ F} → Fin 3 := fun z => Fin.castLE h3 (F.equivFin z)
  have hrank : Function.Injective rank := by
    intro x y hxy
    apply F.equivFin.injective
    apply Fin.ext
    change (rank x).val = (rank y).val
    exact congrArg (fun i : Fin 3 => i.val) hxy
  let c : V → Fin 3 → Bool := fun r i =>
    decide (∃ z : {z : Atom // z ∈ F}, rank z = i ∧ place r 0 ∈ z.val)
  have hBit (r : V) (z : {z : Atom // z ∈ F}) :
      c r (rank z) = true ↔ place r 0 ∈ z.val := by
    change decide (∃ w : {w : Atom // w ∈ F}, rank w = rank z ∧ place r 0 ∈ w.val) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hm⟩
      rwa [hrank hw] at hm
    · exact fun hm => ⟨z, rfl, hm⟩
  apply impossible c
  intro r s h j hp
  apply hTarget (place r j) (place s j) _ hp
  intro z hz hmem
  by_cases hf : z ∈ F
  · exact (hAxis z hf s j).2 ((hBit s ⟨z, hf⟩).1
      (h (rank ⟨z, hf⟩) ((hBit r ⟨z, hf⟩).2 ((hAxis z hf r j).1 hmem))))
  · exact (hOther z hz hf r s j).1 hmem

theorem target_needs (A : Finset Atom) (hside : ∀ z ∈ A, z ∈ CoSideFiveHelpers61261.sides)
    (hTarget : ∀ p q, Respects A p q → p ∈ target → q ∈ target) : 8 ≤ A.card := by
  classical
  let row := A.filter IsRow
  let col := A.filter (fun z => ¬ IsRow z)
  have hrow : 4 ≤ row.card := by
    have row_axis (z : Atom) (hz : z ∈ row) (r j : V) :
        (r, j) ∈ z ↔ (r, 0) ∈ z := by
      rcases (Finset.mem_filter.mp hz).2 with ⟨s, rfl⟩
      rfl
    have row_other (z : Atom) (hz : z ∈ A) (hnot : z ∉ row) (r s j : V) :
        (r, j) ∈ z ↔ (s, j) ∈ z := by
      have hn : ¬ IsRow z := fun h => hnot (Finset.mem_filter.mpr ⟨hz, h⟩)
      have hbase : IsRow z ∨ IsCol z := hside z hz
      have hc := hbase.resolve_left hn
      rcases hc with ⟨s, rfl⟩
      rfl
    have row_impossible (c : V → Fin 3 → Bool)
        (hc : ∀ r s, codeLe (c r) (c s) → ∀ j : V,
          (r, j) ∈ target → (s, j) ∈ target) : False :=
      targetRows c (fun r s h j hmem => hc r s h j hmem)
    exact axis_card A row (fun r j => (r, j)) row_axis row_other hTarget row_impossible
  have hcol : 4 ≤ col.card := by
    have col_axis (z : Atom) (hz : z ∈ col) (r j : V) :
        (j, r) ∈ z ↔ (0, r) ∈ z := by
      obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hz
      have hbase : IsRow z ∨ IsCol z := hside z ha
      have hc := hbase.resolve_left hn
      rcases hc with ⟨s, rfl⟩
      rfl
    have col_other (z : Atom) (hz : z ∈ A) (hnot : z ∉ col) (r s j : V) :
        (j, r) ∈ z ↔ (j, s) ∈ z := by
      have hr : IsRow z := by
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨hz, hn⟩)
      rcases hr with ⟨s, rfl⟩
      rfl
    have col_impossible (c : V → Fin 3 → Bool)
        (hc : ∀ r s, codeLe (c r) (c s) → ∀ j : V,
          (j, r) ∈ target → (j, s) ∈ target) : False :=
      targetCols c (fun r s h j hmem => hc r s h j hmem)
    exact axis_card A col (fun r j => (j, r)) col_axis col_other hTarget col_impossible
  have hd : Disjoint row col := by
    apply Finset.disjoint_left.mpr
    intro z hr hc
    exact (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hr).2
  have hu : row ∪ col = A := by
    ext z
    simp only [row, col, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsum := Finset.card_union_of_disjoint hd
  rw [hu] at hsum
  omega

end CoSideFiveLower61261

theorem PEqualNP.Outside.L_meta_61261 :
  ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
    gs.length ≤ 6 ∧
    {p : Fin 5 × Fin 5 | Nat.testBit 29793345 (5 * p.1.val + p.2.val) = true} ∈
      gs.foldl
        (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
          A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
        {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro h
  obtain ⟨gs, hsize, hout⟩ := h
  change CoSideFiveLower61261.target ∈ gs.foldl CoSideFiveHelpers61261.step CoSideFiveHelpers61261.sides at hout
  obtain ⟨A, hcard, hside, htarget⟩ := CoSideFiveFrontier61261.frontier gs _ _ hout
  have hlarge := CoSideFiveLower61261.target_needs A hside htarget
  omega
