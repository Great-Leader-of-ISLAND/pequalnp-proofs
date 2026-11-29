import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61287
-- No program of at most 6 gates: the table would be a lattice combination of at most 7 free sets (walk back from the
-- output), so of at most 3 row sets or at most 3 column sets, and two rows (or columns) would then not be separated.
-- The bound on free sets and the closure argument follow the approach seen in other submissions for this family.

abbrev Cell := Fin 5 × Fin 5
abbrev G := Set Cell × Set Cell × Bool

abbrev F (A : Set (Set Cell)) (g : G) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

abbrev base : Set (Set Cell) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def Closed (P : Set Cell → Prop) : Prop := ∀ X Y, P X → P Y → P (X ∩ Y) ∧ P (X ∪ Y)

theorem filter_drop {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → p x = false → (l.filter p).length + 1 ≤ l.length
  | [], x, hx, _ => by simp at hx
  | y :: l, x, hx, hp => by
    have hle := List.length_filter_le p l
    rw [List.filter_cons]
    rcases List.mem_cons.1 hx with h | h
    · subst h
      simp only [hp, Bool.false_eq_true, if_false, List.length_cons]
      omega
    · have ih := filter_drop p l x h hp
      split <;> simp only [List.length_cons] <;> omega

theorem sources : ∀ (gs : List G) (A : Set (Set Cell)) (W : List (Set Cell)),
    (∀ w ∈ W, w ∈ gs.foldl F A) →
    ∃ V : List (Set Cell), (∀ v ∈ V, v ∈ A) ∧ V.length ≤ W.length + gs.length ∧
      ∀ P, Closed P → (∀ v ∈ V, P v) → ∀ w ∈ W, P w := by
  intro gs
  induction gs with
  | nil => intro A W h; exact ⟨W, h, by simp, fun P _ hv => hv⟩
  | cons g gs ih =>
    intro A W h
    obtain ⟨V, hV, hlen, hP⟩ := ih (F A g) W h
    classical
    by_cases hall : ∀ v ∈ V, v ∈ A
    · refine ⟨V, hall, ?_, hP⟩
      simp only [List.length_cons]; omega
    · push_neg at hall
      obtain ⟨v0, hv0, hv0A⟩ := hall
      have hin : g.1 ∈ A ∧ g.2.1 ∈ A := by
        rcases hV v0 hv0 with h1 | ⟨h1, h2, -⟩
        · exact absurd h1 hv0A
        · exact ⟨h1, h2⟩
      refine ⟨g.1 :: g.2.1 :: V.filter (fun v => decide (v ∈ A)), ?_, ?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hv
        rcases hv with h | h | ⟨-, hvA⟩
        · rw [h]; exact hin.1
        · rw [h]; exact hin.2
        · exact hvA
      · have hd := filter_drop (fun v => decide (v ∈ A)) V v0 hv0 (by simpa using hv0A)
        simp only [List.length_cons] at hlen ⊢
        omega
      · intro P hc hvs
        apply hP P hc
        intro v hv
        by_cases hvA : v ∈ A
        · exact hvs v (by simp [hv, hvA])
        · rcases hV v hv with h1 | ⟨-, -, hz⟩
          · exact absurd h1 hvA
          · have p1 := hvs g.1 (by simp)
            have p2 := hvs g.2.1 (by simp)
            rw [hz]
            split
            · exact (hc _ _ p1 p2).1
            · exact (hc _ _ p1 p2).2

theorem split : ∀ V : List (Set Cell), (∀ v ∈ V, v ∈ base) →
    ∃ ra cb : List (Set (Fin 5)), ra.length + cb.length = V.length ∧
      ∀ v ∈ V, (∃ a ∈ ra, v = {p | p.1 ∈ a}) ∨ (∃ b ∈ cb, v = {p | p.2 ∈ b})
  | [], _ => ⟨[], [], rfl, by simp⟩
  | v :: V, h => by
    obtain ⟨ra, cb, hl, hm⟩ := split V (fun w hw => h w (by simp [hw]))
    rcases h v (by simp) with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨a :: ra, cb, by simp only [List.length_cons]; omega, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with e | hw
      · exact Or.inl ⟨a, by simp, e.trans ha⟩
      · rcases hm w hw with ⟨a', ha', e⟩ | ⟨b', hb', e⟩
        · exact Or.inl ⟨a', by simp [ha'], e⟩
        · exact Or.inr ⟨b', hb', e⟩
    · refine ⟨ra, b :: cb, by simp only [List.length_cons]; omega, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with e | hw
      · exact Or.inr ⟨b, by simp, e.trans hb⟩
      · rcases hm w hw with ⟨a', ha', e⟩ | ⟨b', hb', e⟩
        · exact Or.inl ⟨a', ha', e⟩
        · exact Or.inr ⟨b', by simp [hb'], e⟩

theorem three {α : Type} : ∀ l : List α, l.length ≤ 3 → ∀ d : α, ∃ x y z : α, ∀ a ∈ l, a = x ∨ a = y ∨ a = z
  | [], _, d => ⟨d, d, d, by simp⟩
  | [x], _, _ => ⟨x, x, x, by simp⟩
  | [x, y], _, _ => ⟨x, y, y, by simp⟩
  | [x, y, z], _, _ => ⟨x, y, z, by simp⟩
  | _ :: _ :: _ :: _ :: _, h, _ => absurd h (by simp only [List.length_cons]; omega)

def tb (u v : Fin 5) : Bool := Nat.testBit 27760737 (5 * u.val + v.val)

def subB (x y : Bool × Bool × Bool) : Bool := (!x.1 || y.1) && (!x.2.1 || y.2.1) && (!x.2.2 || y.2.2)

-- bad i j: line i of the table (row, or column for the second mask) is not inside line j
def badR (i j : Fin 5) : Bool := Nat.testBit 16502452 (5 * i.val + j.val)
def badC (i j : Fin 5) : Bool := Nat.testBit 5957566 (5 * i.val + j.val)

def okB (bad : Fin 5 → Fin 5 → Bool) (f : Fin 5 → Bool × Bool × Bool) : Bool :=
  (List.finRange 5).any fun i => (List.finRange 5).any fun j => (i != j) && subB (f i) (f j) && bad i j

theorem badR_spec : ∀ i j : Fin 5, badR i j = true → ∃ v : Fin 5, tb i v = true ∧ tb j v = false := by
  decide +kernel

theorem badC_spec : ∀ i j : Fin 5, badC i j = true → ∃ u : Fin 5, tb u i = true ∧ tb u j = false := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem certR : ∀ x0 x1 x2 x3 x4 : Bool × Bool × Bool, okB badR ![x0, x1, x2, x3, x4] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem certC : ∀ x0 x1 x2 x3 x4 : Bool × Bool × Bool, okB badC ![x0, x1, x2, x3, x4] = true := by
  decide +kernel

theorem ok_pick (bad : Fin 5 → Fin 5 → Bool) (f : Fin 5 → Bool × Bool × Bool)
    (h : okB bad ![f 0, f 1, f 2, f 3, f 4] = true) :
    ∃ i j : Fin 5, i ≠ j ∧ subB (f i) (f j) = true ∧ bad i j = true := by
  have e : (![f 0, f 1, f 2, f 3, f 4] : Fin 5 → Bool × Bool × Bool) = f := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  simp only [okB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨i, j, hh⟩ := h
  refine ⟨i, j, ?_, ?_, ?_⟩ <;> tauto

open Classical in
theorem sub_mem {α : Type} (s0 s1 s2 : Set α) (i j : α)
    (h : subB (decide (i ∈ s0), decide (i ∈ s1), decide (i ∈ s2))
      (decide (j ∈ s0), decide (j ∈ s1), decide (j ∈ s2)) = true) :
    (i ∈ s0 → j ∈ s0) ∧ (i ∈ s1 → j ∈ s1) ∧ (i ∈ s2 → j ∈ s2) := by
  classical
  simp only [subB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩ <;> tauto

theorem mem_table (u v : Fin 5) :
    ((u, v) ∈ {p : Fin 5 × Fin 5 | Nat.testBit 27760737 (5 * p.1.val + p.2.val) = true}) ↔ tb u v = true :=
  Iff.rfl

-- at most three row sets: two rows are not separated
theorem rows (ra cb : List (Set (Fin 5))) (hra : ra.length ≤ 3)
    (use : ∀ P, Closed P → (∀ a ∈ ra, P {p | p.1 ∈ a}) → (∀ b ∈ cb, P {p | p.2 ∈ b}) →
      P {p : Fin 5 × Fin 5 | Nat.testBit 27760737 (5 * p.1.val + p.2.val) = true}) : False := by
  classical
  obtain ⟨s0, s1, s2, hs⟩ := three ra hra ∅
  let f : Fin 5 → Bool × Bool × Bool := fun u => (decide (u ∈ s0), decide (u ∈ s1), decide (u ∈ s2))
  obtain ⟨i, j, -, hsub, hbad⟩ := ok_pick badR f (certR (f 0) (f 1) (f 2) (f 3) (f 4))
  obtain ⟨v, hi, hj⟩ := badR_spec i j hbad
  have hm := sub_mem s0 s1 s2 i j hsub
  have key := use (fun X => ∀ w, (i, w) ∈ X → (j, w) ∈ X)
    (fun X Y hX hY => ⟨fun w h => ⟨hX w h.1, hY w h.2⟩, fun w h => h.imp (hX w) (hY w)⟩)
    (fun a ha w h => by
      rcases hs a ha with rfl | rfl | rfl
      · exact hm.1 h
      · exact hm.2.1 h
      · exact hm.2.2 h)
    (fun b _ w h => h)
  have := key v ((mem_table i v).2 hi)
  rw [mem_table] at this
  rw [this] at hj
  exact Bool.noConfusion hj

-- at most three column sets: two columns are not separated
theorem cols (ra cb : List (Set (Fin 5))) (hcb : cb.length ≤ 3)
    (use : ∀ P, Closed P → (∀ a ∈ ra, P {p | p.1 ∈ a}) → (∀ b ∈ cb, P {p | p.2 ∈ b}) →
      P {p : Fin 5 × Fin 5 | Nat.testBit 27760737 (5 * p.1.val + p.2.val) = true}) : False := by
  classical
  obtain ⟨s0, s1, s2, hs⟩ := three cb hcb ∅
  let f : Fin 5 → Bool × Bool × Bool := fun u => (decide (u ∈ s0), decide (u ∈ s1), decide (u ∈ s2))
  obtain ⟨i, j, -, hsub, hbad⟩ := ok_pick badC f (certC (f 0) (f 1) (f 2) (f 3) (f 4))
  obtain ⟨u, hi, hj⟩ := badC_spec i j hbad
  have hm := sub_mem s0 s1 s2 i j hsub
  have key := use (fun X => ∀ w, (w, i) ∈ X → (w, j) ∈ X)
    (fun X Y hX hY => ⟨fun w h => ⟨hX w h.1, hY w h.2⟩, fun w h => h.imp (hX w) (hY w)⟩)
    (fun a _ w h => h)
    (fun b hb w h => by
      rcases hs b hb with rfl | rfl | rfl
      · exact hm.1 h
      · exact hm.2.1 h
      · exact hm.2.2 h)
  have := key u ((mem_table u i).2 hi)
  rw [mem_table] at this
  rw [this] at hj
  exact Bool.noConfusion hj

end PEqualNP.Outside.L_meta_61287

theorem PEqualNP.Outside.L_meta_61287 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27760737 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, hT⟩
  obtain ⟨V, hVA, hVlen, hP⟩ := PEqualNP.Outside.L_meta_61287.sources gs PEqualNP.Outside.L_meta_61287.base
    [{p : Fin 5 × Fin 5 | Nat.testBit 27760737 (5 * p.1.val + p.2.val) = true}]
    (fun w hw => by simp only [List.mem_singleton] at hw; rw [hw]; exact hT)
  obtain ⟨ra, cb, hl, hm⟩ := PEqualNP.Outside.L_meta_61287.split V hVA
  have use : ∀ P, PEqualNP.Outside.L_meta_61287.Closed P → (∀ a ∈ ra, P {p | p.1 ∈ a}) → (∀ b ∈ cb, P {p | p.2 ∈ b}) →
      P {p : Fin 5 × Fin 5 | Nat.testBit 27760737 (5 * p.1.val + p.2.val) = true} := by
    intro P hc hr hc'
    refine hP P hc ?_ _ (by simp)
    intro v hv
    rcases hm v hv with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
    · rw [e]; exact hr a ha
    · rw [e]; exact hc' b hb
  simp only [List.length_singleton] at hVlen
  rcases (by omega : ra.length ≤ 3 ∨ cb.length ≤ 3) with h | h
  · exact PEqualNP.Outside.L_meta_61287.rows ra cb h use
  · exact PEqualNP.Outside.L_meta_61287.cols ra cb h use
