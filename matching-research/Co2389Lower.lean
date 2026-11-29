import PEqualNP.Co2389Upper

open Co2389Board Co2389Upper Relation

namespace Co2389Lower

def forward (n : Nat) : Board (Fin n) := Finset.univ.filter (fun z => z.1 < z.2)

theorem mem_forward {n} (z : Fin n × Fin n) : z ∈ forward n ↔ z.1 < z.2 := by
  simp [forward]

private theorem same_pair {n} {a b : Fin n × Fin n} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (h : ({a.1,a.2} : Finset (Fin n)) = {b.1,b.2}) : a = b := by
  have hmin {x y z : Fin n} (hh : x < y) (hz : z ∈ ({x,y} : Finset (Fin n))) : x ≤ z := by
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz : z = x ∨ z = y) with hzx | hzy
    · exact hzx ▸ le_rfl
    · exact hzy ▸ hh.le
  have hmax {x y z : Fin n} (hh : x < y) (hz : z ∈ ({x,y} : Finset (Fin n))) : z ≤ y := by
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz : z = x ∨ z = y) with hzx | hzy
    · exact hzx ▸ hh.le
    · exact hzy ▸ le_rfl
  exact Prod.ext
    (le_antisymm (hmin ha (h.symm ▸ Finset.mem_insert_self b.1 {b.2}))
      (hmin hb (h ▸ Finset.mem_insert_self a.1 {a.2})))
    (le_antisymm (hmax hb (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a.2)))
      (hmax ha (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b.2))))

theorem card_forward (n : Nat) : (forward n).card = n.choose 2 := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  have h : (forward n).card = U.card := by
    apply Finset.card_bij (fun z _ => ({z.1,z.2} : Finset (Fin n)))
    · intro z hz
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simp [ne_of_lt ((mem_forward z).mp hz)]⟩
    · intro a ha b hb h
      exact same_pair ((mem_forward a).mp ha) ((mem_forward b).mp hb) h
    · intro z hz
      obtain ⟨a,b,neq,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hz).2
      rcases lt_or_gt_of_ne neq with lt | gt
      · exact ⟨(a,b),(mem_forward _).mpr lt,rfl⟩
      · refine ⟨(b,a),(mem_forward _).mpr gt,?_⟩
        ext x
        simp [or_comm]
  simpa [U, Finset.card_powersetCard] using h

def stepArc (n k : Nat) (hk : k ≤ n) (i : Fin (k-1)) : Fin n × Fin n :=
  (⟨i.val, by omega⟩,⟨i.val+1, by omega⟩)

def chain (n k : Nat) (hk : k ≤ n) : Board (Fin n) :=
  Finset.univ.map ⟨stepArc n k hk, fun i j h => by
    have hv := congrArg (fun z : Fin n × Fin n => z.1.val) h
    exact Fin.ext hv⟩

@[simp] theorem card_chain (n k : Nat) (hk : k ≤ n) : (chain n k hk).card = k-1 := by
  simp [chain]

theorem chain_sub (n k : Nat) (hk : k ≤ n) : chain n k hk ⊆ forward n := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
  exact (mem_forward _).mpr (Nat.lt_succ_self _)

private theorem chain_path {n k : Nat} (hk : k ≤ n) (E : Board (Fin n))
    (inc : chain n k hk ⊆ E) (i : Fin k) (j : Nat) (hj : j < k) (lt : i.val ≤ j) :
    ReflTransGen (edge E) (Fin.castLE hk i) ⟨j, lt_of_lt_of_le hj hk⟩ := by
  induction j with
  | zero =>
    have eq : Fin.castLE hk i = (⟨0, lt_of_lt_of_le hj hk⟩ : Fin n) := Fin.ext (by
      change i.val = 0
      omega)
    rw [← eq] <;> exact .refl
  | succ j ih =>
    by_cases eq : i.val = j+1
    · have e : Fin.castLE hk i = (⟨j+1, lt_of_lt_of_le hj hk⟩ : Fin n) := Fin.ext eq
      rw [← e] <;> exact .refl
    · have earlier : i.val ≤ j := by omega
      have hj' : j < k := by omega
      refine (ih hj' earlier).tail ?_
      apply inc
      refine Finset.mem_map.mpr ⟨⟨j,by omega⟩, Finset.mem_univ _, ?_⟩
      rfl

private theorem only_id {n : Nat} (F : Board (Fin n)) (up : F ⊆ forward n)
    (p : Equiv.Perm (Fin n)) (h : Valid (diag ∪ F) p) : p = Equiv.refl _ := by
  have monotone (i : Fin n) : i.val ≤ (p i).val := by
    rcases Finset.mem_union.mp (h i) with h₁ | h₂
    · exact le_of_eq (congrArg Fin.val ((mem_diag _).mp h₁))
    · exact le_of_lt ((mem_forward _).mp (up h₂))
  ext i
  apply Fin.ext
  change (p i).val = i.val
  refine le_antisymm ?_ (monotone i)
  by_contra hn
  have less : i.val < (p i).val := Nat.lt_of_not_ge hn
  have absurd : (∑ j : Fin n, j.val) < ∑ j : Fin n, (p j).val :=
    Finset.sum_lt_sum (fun j _ => monotone j) ⟨i, Finset.mem_univ _, less⟩
  exact (Nat.lt_irrefl _) ((Equiv.sum_comp p Fin.val) ▸ absurd)

theorem construction {n t : Nat} (allowed : t ≤ n.choose 2) :
    ∃ E : Board (Fin n), E.card = n+t ∧ (matchings E).card = 1 ∧
      (gains E).card = (min n (t+1)).choose 2 := by
  classical
  let k := min n (t+1)
  have hk : k ≤ n := min_le_left _ _
  have ht : k-1 ≤ t := by
    have h := min_le_right n (t+1)
    omega
  obtain ⟨F, cf, ff, fc⟩ := Finset.exists_subsuperset_card_eq
    (chain_sub n k hk) (by simpa using ht) (by simpa only [card_forward] using allowed)
  let E : Board (Fin n) := diag ∪ F
  have hd : diag ⊆ E := Finset.subset_union_left
  have hf : F ⊆ E := Finset.subset_union_right
  have ce : E.card = n+t := by
    have disj : Disjoint (diag : Board (Fin n)) F := Finset.disjoint_left.mpr (by
      intro z hz hF
      exact (ne_of_lt ((mem_forward z).mp (ff hF))) ((mem_diag z).mp hz))
    simpa [E, fc] using Finset.card_union_of_disjoint disj
  have eu : (matchings E).card = 1 := by
    suffices matchings E = {Equiv.refl (Fin n)} by rw [this]; simp
    ext p
    simp only [mem_matches, Finset.mem_singleton]
    constructor
    · exact only_id F ff p
    · rintro rfl i
      exact hd ((mem_diag (i,i)).mpr rfl)
  refine ⟨E,ce,eu,le_antisymm (Co2389Upper.general E ce eu) ?_⟩
  let pack (z : Fin k × Fin k) : Fin n × Fin n := (Fin.castLE hk z.2, Fin.castLE hk z.1)
  have count : (forward k).card ≤ (gains E).card := by
    apply Finset.card_le_card_of_injOn pack
    · intro z hz
      have hlt := (mem_forward z).mp hz
      change pack z ∈ gains E
      apply (gain_path E hd _ _).mpr
      constructor
      · intro he
        have ne : (pack z).2 < (pack z).1 := hlt
        rcases Finset.mem_union.mp he with l | r
        · exact (ne_of_gt ne) ((mem_diag _).mp l)
        · exact (not_lt_of_ge ne.le) ((mem_forward _).mp (ff r))
      · exact chain_path hk E (fun _ h => hf (cf h)) z.1 z.2.val z.2.isLt hlt.le
    · intro a _ b _ h
      exact Prod.ext (Fin.ext (congrArg (fun z : Fin n × Fin n => z.2.val) h))
        (Fin.ext (congrArg (fun z : Fin n × Fin n => z.1.val) h))
  simpa only [card_forward] using count

end Co2389Lower
