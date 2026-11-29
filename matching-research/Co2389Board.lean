import PEqualNP.Defs

namespace Co2389Board

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Board (V : Type) := Finset (V × V)

def Valid (E : Board V) (p : Equiv.Perm V) : Prop := ∀ i, (i, p i) ∈ E

noncomputable def matchings (E : Board V) : Finset (Equiv.Perm V) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Valid E)

noncomputable def gains (E : Board V) : Board V :=
  let pred : V × V → Prop := fun z => z ∉ E ∧ (matchings E).card < (matchings (insert z E)).card
  @Finset.filter _ pred (fun z => Classical.propDecidable (pred z)) Finset.univ

theorem mem_gains_count (E : Board V) (z : V × V) :
    z ∈ gains E ↔ z ∉ E ∧ (matchings E).card < (matchings (insert z E)).card := by
  simp only [gains, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_matches (E : Board V) (p : Equiv.Perm V) :
    p ∈ matchings E ↔ Valid E p := by simp [matchings]

theorem valid_insert (E : Board V) (z : V × V) (p : Equiv.Perm V)
    (hp : Valid E p) : Valid (insert z E) p :=
  fun i => Finset.mem_insert_of_mem (hp i)

theorem mem_gains (E : Board V) (z : V × V) :
    z ∈ gains E ↔ z ∉ E ∧ ∃ p, Valid (insert z E) p ∧ ¬ Valid E p := by
  classical
  have sub : matchings E ⊆ matchings (insert z E) := fun _ h =>
    (mem_matches _ _).mpr (valid_insert E z _ ((mem_matches _ _).mp h))
  rw [mem_gains_count]
  constructor
  · rintro ⟨hz, hc⟩
    obtain ⟨p,hp,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨hz,p,(mem_matches _ _).mp hp, fun hv => hn ((mem_matches _ _).mpr hv)⟩
  · rintro ⟨hz,p,hp,hn⟩
    refine ⟨hz, ?_⟩
    apply lt_of_le_of_ne (Finset.card_le_card sub)
    intro h
    have eq := Finset.eq_of_subset_of_card_le sub h.symm.le
    exact hn ((mem_matches _ _).mp (eq.symm ▸ (mem_matches _ _).mpr hp))

def col (s : Equiv.Perm V) : V × V ≃ V × V := (Equiv.refl V).prodCongr s.symm

def permCol (s : Equiv.Perm V) : Equiv.Perm V ≃ Equiv.Perm V where
  toFun p := p.trans s.symm
  invFun p := p.trans s
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

def norm (s : Equiv.Perm V) (E : Board V) : Board V := E.map (col s).toEmbedding

@[simp] theorem mem_norm (s : Equiv.Perm V) (E : Board V) (z : V × V) :
    col s z ∈ norm s E ↔ z ∈ E := by simp [norm]

@[simp] theorem norm_insert (s : Equiv.Perm V) (E : Board V) (z : V × V) :
    norm s (insert z E) = insert (col s z) (norm s E) := by simp [norm, Finset.map_insert]

theorem valid_norm (s : Equiv.Perm V) (E : Board V) (p : Equiv.Perm V) :
    Valid E p ↔ Valid (norm s E) (permCol s p) := by
  unfold Valid
  constructor
  · intro h i
    exact (mem_norm s E (i, p i)).mpr (h i)
  · intro h i
    exact (mem_norm s E (i, p i)).mp (h i)

theorem matches_norm_card (s : Equiv.Perm V) (E : Board V) :
    (matchings E).card = (matchings (norm s E)).card := by
  apply Finset.card_bijective (permCol s) (permCol s).bijective
  intro p
  simpa only [mem_matches] using valid_norm s E p

theorem gains_norm_card (s : Equiv.Perm V) (E : Board V) :
    (gains E).card = (gains (norm s E)).card := by
  apply Finset.card_bijective (col s) (col s).bijective
  intro z
  have he : (matchings E).card = (matchings (norm s E)).card := matches_norm_card s E
  have hi : (matchings (insert z E)).card = (matchings (insert (col s z) (norm s E))).card := by
    rw [← norm_insert]
    exact matches_norm_card s _
  simp only [mem_gains_count, mem_norm]
  rw [← he, ← hi]

def diag : Board V := Finset.univ.map ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_diag (z : V × V) : z ∈ (diag : Board V) ↔ z.1 = z.2 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hi)
  · intro h
    exact Finset.mem_map.mpr ⟨z.1, Finset.mem_univ _, Prod.ext rfl h⟩

@[simp] theorem card_diag : (diag : Board V).card = Fintype.card V := by simp [diag]

theorem diagonal_of_one (E : Board V) (h : (matchings E).card = 1) :
    ∃ s : Equiv.Perm V, diag ⊆ norm s E ∧
      ∀ p : Equiv.Perm V, Valid (norm s E) p → p = Equiv.refl V := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h
  have base : s ∈ matchings E := by rw [hs]; exact Finset.mem_singleton_self s
  have ok : Valid (norm s E) (Equiv.refl V) := by
    intro i
    have hi := (mem_norm s E (i,s i)).mpr ((mem_matches _ _).mp base i)
    simpa [col] using hi
  have one : (matchings (norm s E)).card = 1 := (matches_norm_card s E).symm.trans h
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
  have eq : Equiv.refl V = q := by
    have pr := (mem_matches _ _).mpr ok
    rw [hq, Finset.mem_singleton] at pr
    exact pr
  refine ⟨s, ?_, ?_⟩
  · intro z hz
    have hz' : z.1 = z.2 := (mem_diag z).mp hz
    have zeq : z = (z.1,z.1) := Prod.ext rfl hz'.symm
    rw [zeq]
    exact ok z.1
  · intro p hp
    have hm := (mem_matches _ _).mpr hp
    rw [hq, Finset.mem_singleton] at hm
    exact hm.trans eq.symm

end Co2389Board
