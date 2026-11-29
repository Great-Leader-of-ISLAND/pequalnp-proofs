import PEqualNP.Co61200Count
import PEqualNP.Co61200Windows
import PEqualNP.Co61200Lower

namespace Co61200Equality

open Co61200Windows Co61200Count
open scoped BigOperators Classical

noncomputable section

private def evenPort (k : ℕ) : Fin (k / 2) ↪ Fin k where
  toFun i := ⟨2 * i.val, by have h := i.isLt; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change 2*i.val = 2*j.val at he
    exact Fin.ext (by omega)

private def oddPort (k : ℕ) : Fin (k / 2) ↪ Fin k where
  toFun i := ⟨2 * i.val + 1, by have h := i.isLt; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change 2*i.val+1 = 2*j.val+1 at he
    exact Fin.ext (by omega)

private def Closed {k : ℕ} (s : Finset (Fin k)) : Prop :=
  ∀ i j : Fin k, i.val / 2 = j.val / 2 → (i ∈ s ↔ j ∈ s)

private def pick {k : ℕ} (s : Finset (Fin k)) : Finset (Fin (k / 2)) :=
  Finset.univ.filter fun i => evenPort k i ∈ s

private def tailPart {k : ℕ} (s : Finset (Fin k)) : Finset (Fin k) :=
  s.filter fun i => k / 2 ≤ i.val / 2

private theorem tail_index {k : ℕ} {s : Finset (Fin k)} {i : Fin k}
    (h : i ∈ tailPart s) : i.val = 2*(k/2) ∧ k%2 = 1 := by
  have h1 := (Finset.mem_filter.mp h).2
  have h2 := i.isLt
  omega

private theorem tail_price {k : ℕ} (s : Finset (Fin k)) : (tailPart s).card ≤ k % 2 := by
  have one : (tailPart s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext ((tail_index hi).1.trans (tail_index hj).1.symm)
  by_cases h : k % 2 = 1
  · simpa only [h] using one
  · have empty : tailPart s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact h (tail_index hi).2
    simp [empty]

private theorem partition {k : ℕ} {s : Finset (Fin k)} (hs : Closed s) :
    s = ((pick s).map (evenPort k) ∪ (pick s).map (oddPort k)) ∪ tailPart s := by
  ext u
  constructor
  · intro hu
    by_cases h : u.val / 2 < k / 2
    · let i : Fin (k/2) := ⟨u.val / 2,h⟩
      have hdiv : (evenPort k i).val / 2 = u.val / 2 := by
        change (2 * (u.val / 2)) / 2 = u.val / 2
        omega
      have hi : i ∈ pick s := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, (hs _ _ hdiv).mpr hu⟩
      apply Finset.mem_union_left
      by_cases he : u.val % 2 = 0
      · apply Finset.mem_union_left
        refine Finset.mem_map.mpr ⟨i,hi,Fin.ext ?_⟩
        change 2*(u.val/2)=u.val
        omega
      · apply Finset.mem_union_right
        refine Finset.mem_map.mpr ⟨i,hi,Fin.ext ?_⟩
        change 2*(u.val/2)+1=u.val
        omega
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, by omega⟩)
  · intro h
    rcases Finset.mem_union.mp h with huv | ht
    · rcases Finset.mem_union.mp huv with he | ho
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
        exact (Finset.mem_filter.mp hi).2
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ho
        apply (hs (evenPort k i) (oddPort k i) ?_).mp (Finset.mem_filter.mp hi).2
        change (2*i.val)/2 = (2*i.val+1)/2
        omega
    · exact (Finset.mem_filter.mp ht).1

private theorem price {k : ℕ} {s : Finset (Fin k)} (hs : Closed s) :
    s.card = 2*(pick s).card + (tailPart s).card := by
  have dis1 : Disjoint ((pick s).map (evenPort k)) ((pick s).map (oddPort k)) := by
    apply Finset.disjoint_left.mpr
    intro u he ho
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp he
    obtain ⟨j,_,ej⟩ := Finset.mem_map.mp ho
    have eq := congrArg Fin.val (ei.trans ej.symm)
    change 2*i.val = 2*j.val+1 at eq
    omega
  have dis2 : Disjoint ((pick s).map (evenPort k) ∪ (pick s).map (oddPort k)) (tailPart s) := by
    apply Finset.disjoint_left.mpr
    intro u hu ht
    have h := (tail_index ht).1
    rcases Finset.mem_union.mp hu with he | ho
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      have hi := i.isLt
      change 2*i.val = 2*(k/2) at h
      omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ho
      change 2*i.val+1 = 2*(k/2) at h
      omega
  calc
    s.card = (((pick s).map (evenPort k) ∪ (pick s).map (oddPort k)) ∪ tailPart s).card :=
      congrArg Finset.card (partition hs)
    _ = 2*(pick s).card + (tailPart s).card := by
      rw [Finset.card_union_of_disjoint dis2, Finset.card_union_of_disjoint dis1]
      simp only [Finset.card_map]
      omega

private theorem recover {k : ℕ} {s t : Finset (Fin k)} (hs : Closed s) (ht : Closed t)
    (same : pick s = pick t) (count : s.card = t.card) : s = t := by
  have tcount : (tailPart s).card = (tailPart t).card := by
    have h1 := price hs
    have h2 := price ht
    rw [same] at h1
    omega
  have eqtail : tailPart s = tailPart t := by
    by_cases ne : (tailPart s).Nonempty
    · obtain ⟨i,hi⟩ := ne
      have pos := Finset.card_pos.mpr (show (tailPart s).Nonempty from ⟨i,hi⟩)
      have tpos : 0 < (tailPart t).card := by rwa [← tcount]
      obtain ⟨j,hj⟩ := Finset.card_pos.mp tpos
      ext u
      constructor
      · intro hu
        have eq : u = j := Fin.ext ((tail_index hu).1.trans (tail_index hj).1.symm)
        simpa only [eq] using hj
      · intro hu
        have eq : u = i := Fin.ext ((tail_index hu).1.trans (tail_index hi).1.symm)
        simpa only [eq] using hi
    · have e1 := Finset.not_nonempty_iff_eq_empty.mp ne
      have e2 : (tailPart t).card = 0 := by rw [← tcount,e1]; rfl
      exact e1.trans (Finset.card_eq_zero.mp e2).symm
  exact (partition hs).trans (by rw [same,eqtail]; exact (partition ht).symm)

private noncomputable def reflect {q k : ℕ} (a b : Fin q) (s : Finset (Fin k))
    (f : Fin (len q k) → Fin q) (p : Fin (len q k)) : Fin q :=
  if ∃ u ∈ s, u.val / 2 = p.val / (q + 1) then Equiv.swap a b (f p) else f p

private theorem twice {q k : ℕ} (a b : Fin q) (s : Finset (Fin k))
    (f : Fin (len q k) → Fin q) : reflect a b s (reflect a b s f) = f := by
  funext p
  by_cases h : ∃ u ∈ s, u.val / 2 = p.val / (q + 1) <;> simp [reflect,h]

private theorem reflect_legal {q k : ℕ} (a b : Fin q) (s : Finset (Fin k))
    {f : Fin (len q k) → Fin q} (hf : Legal (view q k) f) : Legal (view q k) (reflect a b s f) := by
  intro j x hx y hy eq
  by_cases h : ∃ u ∈ s, u.val / 2 = j.val / 2
  · simp only [reflect,block_of_mem hx,block_of_mem hy,if_pos h] at eq
    exact hf j hx hy ((Equiv.swap a b).injective eq)
  · simp only [reflect,block_of_mem hx,block_of_mem hy,if_neg h] at eq
    exact hf j hx hy eq

private theorem reflect_at {q k : ℕ} (a b : Fin q) (s : Finset (Fin k)) (hs : Closed s)
    (f : Fin (len q k) → Fin q) (u : Fin k) :
    reflect a b s f (port q k u) = if u ∈ s then Equiv.swap a b (f (port q k u)) else f (port q k u) := by
  have flag : (∃ i ∈ s, i.val / 2 = u.val / 2) ↔ u ∈ s := by
    constructor
    · rintro ⟨i,hi,h⟩
      exact (hs i u h).mp hi
    · exact fun hu => ⟨u,hu,rfl⟩
  simp only [reflect,block_port, flag]

private theorem closed_changed {q k : ℕ} (hq : 2 ≤ q) {a b : Fin q} {g : Fin k → Bool}
    {z f : Fin (len q k) → Fin q}
    (hz : z ∈ assignments (view q k) (port q k) a b g 0)
    (hf : Legal (view q k) f) : Closed (changed (port q k) a b g f) := by
  intro i j h
  have eqWant : wanted a b g i = wanted a b g j :=
    (base_eq hz i).symm.trans ((paired hq z (mem_assignments.mp hz).1 i j h).trans (base_eq hz j))
  have eqF := paired hq f hf i j h
  simp only [changed,Finset.mem_filter,Finset.mem_univ,true_and,eqWant,eqF]

private theorem recolor {q k d : ℕ} {a b : Fin q} {g : Fin k → Bool}
    {f : Fin (len q k) → Fin q} (hf : f ∈ assignments (view q k) (port q k) a b g d)
    (hs : Closed (changed (port q k) a b g f)) :
    reflect a b (changed (port q k) a b g f) f ∈ assignments (view q k) (port q k) a b g 0 := by
  let s := changed (port q k) a b g f
  have ports (u : Fin k) : reflect a b s f (port q k u) = wanted a b g u := by
    rw [reflect_at a b s hs]
    by_cases hu : u ∈ s
    · rw [if_pos hu]
      have ne : f (port q k u) ≠ wanted a b g u := (Finset.mem_filter.mp hu).2
      have tw : wanted a b g u = a ∨ wanted a b g u = b := by
        cases e : g u <;> simp [wanted,e]
      rcases (mem_assignments.mp hf).2.1 u with e | e <;> rcases tw with w | w
      · exact (ne (e.trans w.symm)).elim
      · rw [e,w,Equiv.swap_apply_left]
      · rw [e,w,Equiv.swap_apply_right]
      · exact (ne (e.trans w.symm)).elim
    · rw [if_neg hu]
      by_contra h
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine mem_assignments.mpr ⟨reflect_legal a b s (mem_assignments.mp hf).1,?_,?_⟩
  · intro u
    rw [ports]
    cases h : g u <;> simp [wanted,h]
  · have hz : changed (port q k) a b g (reflect a b s f) = ∅ := by
      ext u
      simp [changed,ports u]
    exact Finset.card_eq_zero.mpr hz

theorem exact_count (q k : ℕ) (hq : 2 ≤ q) (a b : Fin q) (hab : a ≠ b) (g : Fin k → Bool)
    (positive : 0 < (assignments (view q k) (port q k) a b g 0).card) (d : ℕ) :
    (assignments (view q k) (port q k) a b g d).card =
      (assignments (view q k) (port q k) a b g 0).card * coefficient k d := by
  classical
  let S := assignments (view q k) (port q k) a b g 0
  let D := assignments (view q k) (port q k) a b g d
  obtain ⟨z,hz⟩ := Finset.card_pos.mp positive
  have closedFor (f : Fin (len q k) → Fin q) (hf : f ∈ D) :
      Closed (changed (port q k) a b g f) :=
    closed_changed hq hz (mem_assignments.mp hf).1
  have sizeFor (f : Fin (len q k) → Fin q) (hf : f ∈ D) :
      (pick (changed (port q k) a b g f)).card = d/2 ∧ d%2 ≤ k%2 := by
    have h := price (closedFor f hf)
    have ht := tail_price (changed (port q k) a b g f)
    have hc := (mem_assignments.mp hf).2.2
    omega
  apply Nat.le_antisymm
  · by_cases parity : d%2 ≤ k%2
    · let M := (Finset.univ : Finset (Fin (k/2))).powersetCard (d/2)
      let encode : ↥D → ↥S × ↥M := fun f =>
        let s := changed (port q k) a b g f.val
        (⟨reflect a b s f.val,recolor f.property (closedFor f.val f.property)⟩,
         ⟨pick s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (sizeFor f.val f.property).1⟩⟩)
      have inj : Function.Injective encode := by
        intro f h eq
        let sf := changed (port q k) a b g f.val
        let sh := changed (port q k) a b g h.val
        have first := congrArg (fun p : ↥S × ↥M => p.1.val) eq
        have second := congrArg (fun p : ↥S × ↥M => p.2.val) eq
        change reflect a b sf f.val = reflect a b sh h.val at first
        change pick sf = pick sh at second
        have meq : sf=sh := recover (closedFor _ f.property) (closedFor _ h.property) second
          ((mem_assignments.mp f.property).2.2.trans (mem_assignments.mp h.property).2.2.symm)
        rw [←meq] at first
        apply Subtype.ext
        have valEq := congrArg (reflect a b sf) first
        simpa only [twice] using valEq
      have bound := Fintype.card_le_of_injective encode inj
      have bound' : D.card ≤ S.card * M.card := by
        simpa only [Fintype.card_prod, Fintype.card_coe] using bound
      have hm : M.card = (k/2).choose (d/2) := by
        simp only [M, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      change D.card ≤ S.card * coefficient k d
      simpa only [hm, coefficient, if_pos parity] using bound'
    · have empty : D = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        exact parity (sizeFor f hf).2
      change D.card ≤ S.card * coefficient k d
      simp [empty]
  · obtain ⟨hp,hv,hu⟩ := shape (k := k) hq
    have h := Co61200Lower.lower (view q k) (port q k) hp hv hu
      (fun _ _ => 1) hab (fun _ => rfl) g d
    simpa [weight] using h

end

end Co61200Equality
