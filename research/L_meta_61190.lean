import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61190
-- Medians of label tuples and majorities of Boolean words, proved by plain order reasoning (no search).
-- Every claim is general in n, c, k, d, s and g.

theorem med_ge {α : Type*} [LinearOrder α] {x y z t : α}
    (h : (t ≤ x ∧ t ≤ y) ∨ (t ≤ x ∧ t ≤ z) ∨ (t ≤ y ∧ t ≤ z)) :
    t ≤ max (min x y) (min (max x y) z) := by
  simp only [le_max_iff, le_min_iff]
  tauto

theorem med_le {α : Type*} [LinearOrder α] {x y z t : α}
    (h : (x ≤ t ∧ y ≤ t) ∨ (x ≤ t ∧ z ≤ t) ∨ (y ≤ t ∧ z ≤ t)) :
    max (min x y) (min (max x y) z) ≤ t := by
  simp only [max_le_iff, min_le_iff]
  tauto

-- an upward-closed property held by two of the three arguments holds at their median
theorem two_lower {α : Type*} [LinearOrder α] (P : α → Prop) (hP : ∀ u w, P u → u ≤ w → P w)
    {x y z : α} (h : (P x ∧ P y) ∨ (P x ∧ P z) ∨ (P y ∧ P z)) :
    P (max (min x y) (min (max x y) z)) := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
  · rcases le_total x y with h | h
    · exact hP x _ hx (med_ge (x := x) (y := y) (z := z) (Or.inl ⟨le_rfl, h⟩))
    · exact hP y _ hy (med_ge (x := x) (y := y) (z := z) (Or.inl ⟨h, le_rfl⟩))
  · rcases le_total x z with h | h
    · exact hP x _ hx (med_ge (x := x) (y := y) (z := z) (Or.inr (Or.inl ⟨le_rfl, h⟩)))
    · exact hP z _ hz (med_ge (x := x) (y := y) (z := z) (Or.inr (Or.inl ⟨h, le_rfl⟩)))
  · rcases le_total y z with h | h
    · exact hP y _ hy (med_ge (x := x) (y := y) (z := z) (Or.inr (Or.inr ⟨le_rfl, h⟩)))
    · exact hP z _ hz (med_ge (x := x) (y := y) (z := z) (Or.inr (Or.inr ⟨h, le_rfl⟩)))

-- the same for a downward-closed property
theorem two_upper {α : Type*} [LinearOrder α] (P : α → Prop) (hP : ∀ u w, P u → w ≤ u → P w)
    {x y z : α} (h : (P x ∧ P y) ∨ (P x ∧ P z) ∨ (P y ∧ P z)) :
    P (max (min x y) (min (max x y) z)) := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
  · rcases le_total x y with h | h
    · exact hP y _ hy (med_le (x := x) (y := y) (z := z) (Or.inl ⟨h, le_rfl⟩))
    · exact hP x _ hx (med_le (x := x) (y := y) (z := z) (Or.inl ⟨le_rfl, h⟩))
  · rcases le_total x z with h | h
    · exact hP z _ hz (med_le (x := x) (y := y) (z := z) (Or.inr (Or.inl ⟨h, le_rfl⟩)))
    · exact hP x _ hx (med_le (x := x) (y := y) (z := z) (Or.inr (Or.inl ⟨le_rfl, h⟩)))
  · rcases le_total y z with h | h
    · exact hP z _ hz (med_le (x := x) (y := y) (z := z) (Or.inr (Or.inr ⟨h, le_rfl⟩)))
    · exact hP y _ hy (med_le (x := x) (y := y) (z := z) (Or.inr (Or.inr ⟨le_rfl, h⟩)))

theorem maj_two : ∀ a b c : Bool,
    (a = ((a && b) || (a && c) || (b && c)) ∧ b = ((a && b) || (a && c) || (b && c))) ∨
    (a = ((a && b) || (a && c) || (b && c)) ∧ c = ((a && b) || (a && c) || (b && c))) ∨
    (b = ((a && b) || (a && c) || (b && c)) ∧ c = ((a && b) || (a && c) || (b && c))) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide

theorem maj_of_two : ∀ a b c v : Bool,
    ((a = v ∧ b = v) ∨ (a = v ∧ c = v) ∨ (b = v ∧ c = v)) →
    ((a && b) || (a && c) || (b && c)) = v := by
  intro a b c v
  cases a <;> cases b <;> cases c <;> cases v <;> decide

theorem ne_not : ∀ b c : Bool, b ≠ c → b = !c := by
  intro b c
  cases b <;> cases c <;> decide

theorem self_ne_not : ∀ b : Bool, b ≠ !b := by
  intro b
  cases b <;> decide

-- a box given by lower and upper sample witnesses is closed under coordinatewise medians
theorem box_med {N : Type} {c : Nat} {d : Fin c → Nat} (L : N → Prop) (s : N → (j : Fin c) → Fin (d j))
    (B : ((j : Fin c) → Fin (d j)) → Prop)
    (hB : ∀ t, B t ↔ (∃ a, L a) ∧ ∀ j, (∃ a, L a ∧ s a j ≤ t j) ∧ (∃ b, L b ∧ t j ≤ s b j))
    (p q r : (j : Fin c) → Fin (d j))
    (h : (B p ∧ B q) ∨ (B p ∧ B r) ∨ (B q ∧ B r)) :
    B (fun j => max (min (p j) (q j)) (min (max (p j) (q j)) (r j))) := by
  have h0 : ∃ a, L a := by
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact ((hB _).1 h1).1
  rw [hB]
  refine ⟨h0, fun j => ⟨?_, ?_⟩⟩
  · refine two_lower (fun u => ∃ a, L a ∧ s a j ≤ u) ?_ ?_
    · intro u w hu hw
      obtain ⟨a, ha, h1⟩ := hu
      exact ⟨a, ha, h1.trans hw⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(((hB _).1 h1).2 j).1, (((hB _).1 h2).2 j).1⟩
      · exact Or.inr (Or.inl ⟨(((hB _).1 h1).2 j).1, (((hB _).1 h2).2 j).1⟩)
      · exact Or.inr (Or.inr ⟨(((hB _).1 h1).2 j).1, (((hB _).1 h2).2 j).1⟩)
  · refine two_upper (fun u => ∃ b, L b ∧ u ≤ s b j) ?_ ?_
    · intro u w hu hw
      obtain ⟨b, hb, h1⟩ := hu
      exact ⟨b, hb, hw.trans h1⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(((hB _).1 h1).2 j).2, (((hB _).1 h2).2 j).2⟩
      · exact Or.inr (Or.inl ⟨(((hB _).1 h1).2 j).2, (((hB _).1 h2).2 j).2⟩)
      · exact Or.inr (Or.inr ⟨(((hB _).1 h1).2 j).2, (((hB _).1 h2).2 j).2⟩)

-- a sampled tuple inside the box of bit value v is reached by medians with samples carrying v,
-- fixing one coordinate at a time, so every median-preserved relation containing the samples
-- pairs that tuple with a word whose bit is v
theorem reach {N : Type} {c k : Nat} {d : Fin c → Nat} (s : N → (j : Fin c) → Fin (d j))
    (g : N → Fin k → Bool) (R : ((j : Fin c) → Fin (d j)) → (Fin k → Bool) → Prop)
    (hR : ∀ (a b e : (j : Fin c) → Fin (d j)) (x y z : Fin k → Bool), R a x → R b y → R e z →
      R (fun j => max (min (a j) (b j)) (min (max (a j) (b j)) (e j)))
        (fun i => (x i && y i) || (x i && z i) || (y i && z i)))
    (hs : ∀ u, R (s u) (g u)) (a : N) (i : Fin k) (v : Bool)
    (h0 : ∃ a', g a' i = v)
    (hl : ∀ j, ∃ a', g a' i = v ∧ s a' j ≤ s a j)
    (hh : ∀ j, ∃ b', g b' i = v ∧ s a j ≤ s b' j) :
    ∃ y, R (s a) y ∧ y i = v := by
  have key : ∀ m : Nat, ∃ (z : (j : Fin c) → Fin (d j)) (y : Fin k → Bool),
      R z y ∧ y i = v ∧ ∀ j : Fin c, j.val < m → z j = s a j := by
    intro m
    induction m with
    | zero =>
      obtain ⟨a', ha'⟩ := h0
      exact ⟨s a', g a', hs a', ha', fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨z, y, hzy, hyi, hz⟩ := ih
      by_cases hm : m < c
      · obtain ⟨j0, hj0⟩ : ∃ j0 : Fin c, j0.val = m := ⟨⟨m, hm⟩, rfl⟩
        have fixold : ∀ (w : (j : Fin c) → Fin (d j)) (j : Fin c), j.val < m →
            max (min (s a j) (z j)) (min (max (s a j) (z j)) (w j)) = s a j := by
          intro w j hj
          rw [hz j hj]
          exact le_antisymm (med_le (Or.inl ⟨le_rfl, le_rfl⟩)) (med_ge (Or.inl ⟨le_rfl, le_rfl⟩))
        rcases le_total (z j0) (s a j0) with hle | hle
        · obtain ⟨b', hb', hb'le⟩ := hh j0
          refine ⟨fun j => max (min (s a j) (z j)) (min (max (s a j) (z j)) (s b' j)),
            fun i => (g a i && y i) || (g a i && g b' i) || (y i && g b' i),
            hR _ _ _ _ _ _ (hs a) hzy (hs b'),
            maj_of_two (g a i) (y i) (g b' i) v (Or.inr (Or.inr ⟨hyi, hb'⟩)), ?_⟩
          intro j hj
          rcases Nat.lt_or_ge j.val m with hj' | hj'
          · exact fixold _ j hj'
          · have hjj : j = j0 := Fin.ext (by omega)
            subst hjj
            exact le_antisymm (med_le (Or.inl ⟨le_rfl, hle⟩))
              (med_ge (Or.inr (Or.inl ⟨le_rfl, hb'le⟩)))
        · obtain ⟨a', ha', ha'le⟩ := hl j0
          refine ⟨fun j => max (min (s a j) (z j)) (min (max (s a j) (z j)) (s a' j)),
            fun i => (g a i && y i) || (g a i && g a' i) || (y i && g a' i),
            hR _ _ _ _ _ _ (hs a) hzy (hs a'),
            maj_of_two (g a i) (y i) (g a' i) v (Or.inr (Or.inr ⟨hyi, ha'⟩)), ?_⟩
          intro j hj
          rcases Nat.lt_or_ge j.val m with hj' | hj'
          · exact fixold _ j hj'
          · have hjj : j = j0 := Fin.ext (by omega)
            subst hjj
            exact le_antisymm (med_le (Or.inr (Or.inl ⟨le_rfl, ha'le⟩)))
              (med_ge (Or.inl ⟨le_rfl, hle⟩))
      · exact ⟨z, y, hzy, hyi, fun j hj => hz j (by have := j.isLt; omega)⟩
  obtain ⟨z, y, hzy, hyi, hz⟩ := key c
  have hzs : z = s a := funext fun j => hz j j.isLt
  subst hzs
  exact ⟨y, hzy, hyi⟩

end PEqualNP.Outside.L_meta_61190

theorem PEqualNP.Outside.L_meta_61190 : (∀ n c k : Nat, let N := Fin n
  let C := Fin c
  let I := Fin k
  ∀ d : C → Nat, let S := (j : C) → Fin (d j)
  let W := I → Bool
  let sm := fun (a b e : S) (j : C) => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
  let wm := fun (x y z : W) i => (x i && y i) || (x i && z i) || (y i && z i)
  let stable := fun (R : S → W → Prop) => ∀ a b e x y z,
    R a x → R b y → R e z → R (sm a b e) (wm x y z)
  ∀ (s : N → S) (g : N → W),
    let box := fun (i : I) (v : Bool) (t : S) =>
      (∃ a, g a i = v) ∧ ∀ j, ∃ a b, g a i = v ∧ g b i = v ∧ s a j ≤ t j ∧ t j ≤ s b j
    let canonical := fun (t : S) (y : W) => ∀ i, box i (y i) t
    stable canonical ∧ (∀ a, canonical (s a) (g a)) ∧
    (∀ a i v, box i v (s a) ↔ ∀ R, stable R → (∀ u, R (s u) (g u)) →
      ∃ y, R (s a) y ∧ y i = v) ∧
    ((∃ R, stable R ∧ ∀ a y, R (s a) y ↔ y = g a) ↔
      ∀ a i, ¬ box i (!(g a i)) (s a))) := by
  intro n c k N C I d S W sm wm stable s g box canonical
  have tr : ∀ i (w w' : Bool) t, w = w' → box i w t → box i w' t := by
    intro i w w' t h hb
    subst h
    exact hb
  have hboxiff : ∀ i v t, box i v t ↔ (∃ a, g a i = v) ∧
      ∀ j, (∃ a, g a i = v ∧ s a j ≤ t j) ∧ (∃ b, g b i = v ∧ t j ≤ s b j) := by
    intro i v t
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun j => ?_⟩
      obtain ⟨a, b, ha, hb, h1, h2⟩ := h j
      exact ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun j => ?_⟩
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := h j
      exact ⟨a, b, ha, hb, h1, h2⟩
  have hstab : stable canonical := by
    intro a b e x y z ha hb he i
    have hm := PEqualNP.Outside.L_meta_61190.maj_two (x i) (y i) (z i)
    apply PEqualNP.Outside.L_meta_61190.box_med (fun u => g u i = wm x y z i) s
      (box i (wm x y z i)) (hboxiff i _) a b e
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨tr i _ _ a h1 (ha i), tr i _ _ b h2 (hb i)⟩
    · exact Or.inr (Or.inl ⟨tr i _ _ a h1 (ha i), tr i _ _ e h2 (he i)⟩)
    · exact Or.inr (Or.inr ⟨tr i _ _ b h1 (hb i), tr i _ _ e h2 (he i)⟩)
  have hsamp : ∀ a, canonical (s a) (g a) := by
    intro a i
    exact ⟨⟨a, rfl⟩, fun j => ⟨a, a, rfl, rfl, le_rfl, le_rfl⟩⟩
  have part3 : ∀ a i v, box i v (s a) ↔ ∀ R, stable R → (∀ u, R (s u) (g u)) →
      ∃ y, R (s a) y ∧ y i = v := by
    intro a i v
    constructor
    · intro hbox R hR hs
      obtain ⟨h0, h⟩ := hbox
      refine PEqualNP.Outside.L_meta_61190.reach s g R hR hs a i v h0 (fun j => ?_) (fun j => ?_)
      · obtain ⟨a1, b1, h1, -, h2, -⟩ := h j
        exact ⟨a1, h1, h2⟩
      · obtain ⟨a1, b1, -, h1, -, h2⟩ := h j
        exact ⟨b1, h1, h2⟩
    · intro h
      obtain ⟨y, hy, hyi⟩ := h canonical hstab hsamp
      have hb := hy i
      rw [hyi] at hb
      exact hb
  refine ⟨hstab, hsamp, part3, ?_⟩
  constructor
  · rintro ⟨R, hR, hRg⟩ a i hbad
    obtain ⟨y, hy, hyi⟩ := (part3 a i (!(g a i))).1 hbad R hR (fun u => (hRg u (g u)).2 rfl)
    have hya := (hRg a y).1 hy
    subst hya
    exact PEqualNP.Outside.L_meta_61190.self_ne_not _ hyi
  · intro hno
    refine ⟨canonical, hstab, fun a y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · funext i
      by_contra hne
      apply hno a i
      have e : y i = !(g a i) := PEqualNP.Outside.L_meta_61190.ne_not _ _ hne
      rw [← e]
      exact hy i
    · subst hy
      exact hsamp a
