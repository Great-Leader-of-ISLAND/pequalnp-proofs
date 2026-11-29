import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Co61200Flip

open scoped BigOperators Classical

abbrev Legal {c m q : ℕ} (view : Fin m → Finset (Fin c)) (f : Fin c → Fin q) :=
  ∀ j, Set.InjOn f (↑(view j) : Set (Fin c))

def Two {q : ℕ} (a b x : Fin q) : Prop := x = a ∨ x = b

def graph {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) : SimpleGraph (Fin c) where
  Adj x y := x ≠ y ∧ Two a b (f x) ∧ Two a b (f y) ∧
    ∃ j, x ∈ view j ∧ y ∈ view j
  symm := ⟨by
    rintro x y ⟨xy,hx,hy,j,vx,vy⟩
    exact ⟨xy.symm,hy,hx,j,vy,vx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def component {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (p : Fin c) : Finset (Fin c) :=
  ((graph view a b f).connectedComponentMk p).supp.toFinset

theorem component_of_adj {c m q : ℕ} {view : Fin m → Finset (Fin c)} {a b : Fin q}
    {f : Fin c → Fin q} {x y : Fin c} (h : (graph view a b f).Adj x y) :
    component view a b f x = component view a b f y := by
  exact congrArg (fun C : (graph view a b f).ConnectedComponent => C.supp.toFinset)
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)

noncomputable def flip {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (p : Fin c) : Fin q :=
  if pick (component view a b f p) then Equiv.swap a b (f p) else f p

private theorem swap_two {q : ℕ} (a b x : Fin q) :
    Two a b (Equiv.swap a b x) ↔ Two a b x := by
  by_cases ha : x = a
  · simp [ha,Two]
  by_cases hb : x = b
  · simp [hb,Two]
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem flip_two {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (p : Fin c) :
    Two a b (flip view a b f pick p) ↔ Two a b (f p) := by
  unfold flip
  split
  · exact swap_two _ _ _
  · rfl

theorem graph_flip {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) :
    graph view a b (flip view a b f pick) = graph view a b f := by
  ext x y
  change (x ≠ y ∧ Two a b (flip view a b f pick x) ∧ Two a b (flip view a b f pick y) ∧ _) ↔ _
  rw [flip_two,flip_two]

theorem component_flip {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (p : Fin c) :
    component view a b (flip view a b f pick) p = component view a b f p := by
  unfold component
  rw [graph_flip]

theorem flip_involutive {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) :
    flip view a b (flip view a b f pick) pick = f := by
  funext p
  change (if pick (component view a b (flip view a b f pick) p)
    then Equiv.swap a b (flip view a b f pick p) else flip view a b f pick p) = f p
  rw [component_flip]
  by_cases h : pick (component view a b f p) = true <;> simp [flip,h]

theorem flip_legal {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (leg : Legal view f) :
    Legal view (flip view a b f pick) := by
  intro j x hx y hy same
  by_contra ne
  by_cases ax : Two a b (f x)
  · have ay : Two a b (f y) := (flip_two view a b f pick y).mp
      (same ▸ (flip_two view a b f pick x).mpr ax)
    have agree := component_of_adj (show (graph view a b f).Adj x y from ⟨ne,ax,ay,j,hx,hy⟩)
    by_cases h : pick (component view a b f y) = true
    · simp only [flip,agree,if_pos h] at same
      exact ne (leg j hx hy ((Equiv.swap a b).injective same))
    · simp only [flip,agree,if_neg h] at same
      exact ne (leg j hx hy same)
  · have ay : ¬ Two a b (f y) := fun z => ax ((flip_two view a b f pick x).mp
      (same.symm ▸ (flip_two view a b f pick y).mpr z))
    have fixed (p : Fin c) (outside : ¬ Two a b (f p)) : flip view a b f pick p = f p := by
      simp [flip, Equiv.swap_apply_of_ne_of_ne (fun h => outside (Or.inl h)) (fun h => outside (Or.inr h))]
    exact ne (leg j hx hy ((fixed _ ax).symm.trans (same.trans (fixed _ ay))))

theorem flip_weight {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (w : Fin c → Fin q → ℕ)
    (balance : ∀ p, w p a = w p b) (p : Fin c) :
    w p (flip view a b f pick p) = w p (f p) := by
  by_cases ha : f p = a
  · by_cases h : pick (component view a b f p) = true <;> simp [flip,h,ha,balance p]
  by_cases hb : f p = b
  · by_cases h : pick (component view a b f p) = true <;> simp [flip,h,hb,balance p]
  · simp [flip,Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem other_unique {q : ℕ} {a b x y z : Fin q}
    (hx : Two a b x) (hy : Two a b y) (hz : Two a b z)
    (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> grind

private theorem component_degree {c m q : ℕ} (view : Fin m → Finset (Fin c))
    (a b : Fin q) (f : Fin c → Fin q) (leg : Legal view f)
    (D : (graph view a b f).ConnectedComponent) (x : D) :
    D.toSimpleGraph.degree x ≤ (Finset.univ.filter (fun j => x.val ∈ view j)).card := by
  classical
  let N := D.toSimpleGraph.neighborFinset x
  let V := Finset.univ.filter (fun j => x.val ∈ view j)
  have edge (y : ↥N) : (graph view a b f).Adj x.val y.val.val :=
    (D.toSimpleGraph.mem_neighborFinset x y.val).mp y.property
  have witness (y : ↥N) : ∃ j, x.val ∈ view j ∧ y.val.val ∈ view j := (edge y).2.2.2
  choose ticket hx hy using witness
  have diff (y : ↥N) : f x.val ≠ f y.val.val :=
    fun eq => (edge y).1 (leg (ticket y) (hx y) (hy y) eq)
  let place (y : ↥N) : ↥V := ⟨ticket y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx y⟩⟩
  change N.card ≤ V.card
  apply Finset.card_le_card_of_injective (f := place)
  intro y z eq
  have ticket_eq : ticket y = ticket z := congrArg Subtype.val eq
  have colors : f y.val.val = f z.val.val := other_unique
    (edge y).2.1 (edge y).2.2.1 (edge z).2.2.1 (diff y) (diff z)
  exact Subtype.ext (Subtype.ext (leg (ticket y) (hy y) (by simpa only [ticket_eq] using hy z) colors))

private theorem max_two_ends {X : Type*} [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
    (connected : H.Connected) (ends : Finset X)
    (cap : ∀ x, H.degree x ≤ 2) (endCap : ∀ x ∈ ends, H.degree x ≤ 1) : ends.card ≤ 2 := by
  classical
  have point (x : X) : H.degree x + (if x ∈ ends then 1 else 0) ≤ 2 := by
    by_cases h : x ∈ ends
    · simpa [h] using (Nat.add_le_add_right (endCap x h) 1)
    · simpa [h] using cap x
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => point x)
  have indicator : (∑ x : X, if x ∈ ends then 1 else 0) = ends.card := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, indicator] at total
  have capTotal : 2 * H.edgeFinset.card + ends.card ≤ Fintype.card X * 2 := by
    simpa [nsmul_eq_mul] using total
  have lower : Fintype.card X ≤ H.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using
      connected.card_vert_le_card_edgeSet_add_one
  omega

theorem self_mem_component {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (x : Fin c) : x ∈ component view a b f x := by
  apply Set.mem_toFinset.mpr
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

theorem component_ports_le_two {c m q k : ℕ} (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (a b : Fin q) (f : Fin c → Fin q) (leg : Legal view f)
    (inj : Function.Injective port)
    (cap : ∀ x, (Finset.univ.filter (fun j => x ∈ view j)).card ≤ 2)
    (endCap : ∀ u, (Finset.univ.filter (fun j => port u ∈ view j)).card ≤ 1)
    (C : Finset (Fin c)) :
    (Finset.univ.filter (fun u => component view a b f (port u) = C)).card ≤ 2 := by
  classical
  let U := Finset.univ.filter (fun u => component view a b f (port u) = C)
  change U.card ≤ 2
  by_cases present : U.Nonempty
  · obtain ⟨u,hu⟩ := present
    let D := (graph view a b f).connectedComponentMk (port u)
    have key (v : Fin k) (hv : v ∈ U) : component view a b f (port v) = C :=
      (Finset.mem_filter.mp hv).2
    have existsPin (v : ↥U) : port v.val ∈ D.supp := by
      apply Set.mem_toFinset.mp
      change port v.val ∈ component view a b f (port u)
      rw [key u hu, ← key v.val v.property]
      exact self_mem_component view a b f (port v.val)
    let embed : ↥U ↪ D := ⟨fun v => ⟨port v.val,existsPin v⟩,
      fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq))⟩
    let ends := (Finset.univ : Finset ↥U).map embed
    have low (x : D) : D.toSimpleGraph.degree x ≤ 2 :=
      (component_degree view a b f leg D x).trans (cap x.val)
    have lower (x : D) (hx : x ∈ ends) : D.toSimpleGraph.degree x ≤ 1 := by
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
      exact (component_degree view a b f leg D (embed v)).trans (endCap v.val)
    have h := max_two_ends D.toSimpleGraph D.connected_toSimpleGraph ends low lower
    simpa [ends] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp present]

end Co61200Flip
