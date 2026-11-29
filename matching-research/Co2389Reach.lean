import PEqualNP.Defs

namespace Co2389Reach

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex already reached can close its own path back to the start.
Its permutation fixes all vertices outside the current visited set. -/
private def Prefix (r : V → V → Prop) (start last : V) : Prop :=
  ∃ S : Finset V, last ∈ S ∧ ∀ w ∈ S, ∃ p : Equiv.Perm V,
    p w = start ∧ (∀ i, i ≠ w → r i (p i)) ∧ (∀ i, i ∉ S → p i = i)

private theorem prefix_of_reach (r : V → V → Prop) (diag : ∀ i, r i i) {b a : V}
    (walk : Relation.ReflTransGen r b a) : Prefix r b a := by
  classical
  induction walk with
  | refl =>
    refine ⟨{b}, by simp, ?_⟩
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨Equiv.refl V, rfl, fun i _ => diag i, fun _ _ => rfl⟩
  | @tail x y prior edge ih =>
    obtain ⟨S, hx, data⟩ := ih
    by_cases hy : y ∈ S
    · exact ⟨S, hy, data⟩
    · refine ⟨insert y S, Finset.mem_insert_self _ _, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with eq | old
      · subst w
        obtain ⟨p, px, good, fix⟩ := data x hx
        refine ⟨(Equiv.swap x y).trans p, ?_, ?_, ?_⟩
        · simpa only [Equiv.trans_apply, Equiv.swap_apply_right] using px
        · intro i hiy
          by_cases hix : i = x
          · subst i
            simpa only [Equiv.trans_apply, Equiv.swap_apply_left, fix y hy] using edge
          · simpa only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hix hiy] using good i hix
        · intro i hi
          have hiy : i ≠ y := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
          have hs : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
          have hix : i ≠ x := by
            rintro rfl
            exact hs hx
          simpa only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hix hiy] using fix i hs
      · obtain ⟨p, pw, good, fix⟩ := data w old
        exact ⟨p, pw, good, fun i hi => fix i (fun hiS => hi (Finset.mem_insert_of_mem hiS))⟩

/-- A directed path from b to a closes to a permutation, using a → b at a. -/
theorem perm_of_reach (r : V → V → Prop) (diag : ∀ i, r i i) {b a : V}
    (walk : Relation.ReflTransGen r b a) :
    ∃ p : Equiv.Perm V, p a = b ∧ ∀ i, i ≠ a → r i (p i) := by
  obtain ⟨S, ha, data⟩ := prefix_of_reach r diag walk
  obtain ⟨p, h, good, _⟩ := data a ha
  exact ⟨p, h, good⟩

/-- If a permutation uses only old arcs except at a, its arc a → b closes an old path. -/
theorem reach_of_perm (r : V → V → Prop) {b a : V} (p : Equiv.Perm V)
    (hp : p a = b) (good : ∀ i, i ≠ a → r i (p i)) : Relation.ReflTransGen r b a := by
  classical
  by_contra noPath
  let S : Finset V := Finset.univ.filter (fun i => Relation.ReflTransGen r b i)
  have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have ha : a ∉ S := fun h => noPath (Finset.mem_filter.mp h).2
  have sub : S.image p ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have reach : Relation.ReflTransGen r b x := (Finset.mem_filter.mp hx).2
    have ne : x ≠ a := fun e => ha (e ▸ hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach.tail (good x ne)⟩
  have eq : S.image p = S := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ p.injective])
  have hImage : b ∈ S.image p := eq.symm ▸ hb
  obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hImage
  have hxa : x = a := p.injective (hxb.trans hp.symm)
  exact ha (hxa ▸ hx)

theorem reach_iff_perm (r : V → V → Prop) (diag : ∀ i, r i i) {b a : V} :
    Relation.ReflTransGen r b a ↔ ∃ p : Equiv.Perm V, p a = b ∧ ∀ i, i ≠ a → r i (p i) := by
  constructor
  · exact perm_of_reach r diag
  · rintro ⟨p, h, good⟩
    exact reach_of_perm r p h good

/-- If the identity is the only permitted permutation, directed reachability is antisymmetric. -/
theorem reach_antisymm (r : V → V → Prop) (diag : ∀ i, r i i)
    (unique : ∀ p : Equiv.Perm V, (∀ i, r i (p i)) → p = Equiv.refl V)
    {a b : V} (forth : Relation.ReflTransGen r a b) (back : Relation.ReflTransGen r b a) :
    a = b := by
  have edge_eq {u v : V} (edge : r u v) (rev : Relation.ReflTransGen r v u) : u = v := by
    obtain ⟨p, huv, good⟩ := perm_of_reach r diag rev
    have hp : p = Equiv.refl V := unique p (by
      intro i
      by_cases h : i = u
      · subst i
        simpa only [huv] using edge
      · exact good i h)
    simpa only [hp, Equiv.refl_apply] using huv
  revert back
  induction forth with
  | refl => intro _; rfl
  | @tail x y path edge ih =>
    intro rev
    have eq : x = y := edge_eq edge (rev.trans path)
    exact (ih ((Relation.ReflTransGen.single edge).trans rev)).trans eq

end Co2389Reach
