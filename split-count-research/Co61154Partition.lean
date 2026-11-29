import PEqualNP.Defs

namespace Co61154Partition

open Finset

abbrev Cells (m : ℕ) := Finset (Fin m)
abbrev Load (h : ℕ) := Fin h → ℕ

def load {m h : ℕ} (w : Fin m → Load h) (S : Cells m) : Load h :=
  fun j => ∑ i ∈ S, w i j

noncomputable def solutions {m h : ℕ} (w : Fin m → Load h) (b : Load h) (S : Cells m) :
    Finset (Cells m) := by
  classical
  exact S.powerset.filter (fun T => load w T = b)

noncomputable def spectrum {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A : Cells m) :
    Finset (Load h) := by
  classical
  exact (solutions w b Finset.univ).image (fun S => load w (S ∩ A))

@[simp] theorem mem_exact {m h : ℕ} (w : Fin m → Load h) (b : Load h) (S T : Cells m) :
    T ∈ solutions w b S ↔ T ⊆ S ∧ load w T = b := by
  classical
  simp [solutions]

theorem mem_spectrum {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A : Cells m) (p : Load h) :
    p ∈ spectrum w b A ↔ ∃ S : Cells m, load w S = b ∧ load w (S ∩ A) = p := by
  classical
  simp only [spectrum, Finset.mem_image, mem_exact, subset_univ, true_and]

theorem sum_mono {m h : ℕ} (w : Fin m → Load h) {S T : Cells m} (sub : S ⊆ T) :
    load w S ≤ load w T := by
  intro j
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem load_union {m h : ℕ} (w : Fin m → Load h) (S T : Cells m) (d : Disjoint S T) :
    load w (S ∪ T) = load w S + load w T := by
  funext j
  exact Finset.sum_union d

theorem split_union {m : ℕ} (S A : Cells m) : S ∩ A ∪ S \ A = S := by
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

theorem split_disjoint {m : ℕ} (S T A : Cells m) : Disjoint (S ∩ A) (T \ A) := by
  exact Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).2)

theorem split_load {m h : ℕ} (w : Fin m → Load h) (S A : Cells m) :
    load w (S ∩ A) + load w (S \ A) = load w S := by
  rw [← load_union w _ _ (split_disjoint S S A), split_union]

theorem union_left {m : ℕ} {L R A : Cells m} (left : L ⊆ A) (right : Disjoint R A) :
    (L ∪ R) ∩ A = L := by
  ext i
  constructor
  · intro hi
    obtain ⟨hU,hA⟩ := Finset.mem_inter.mp hi
    exact (Finset.mem_union.mp hU).resolve_right (fun hR => Finset.disjoint_left.mp right hR hA)
  · intro hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hi,left hi⟩

theorem union_right {m : ℕ} {L R A : Cells m} (left : L ⊆ A) (right : Disjoint R A) :
    (L ∪ R) \ A = R := by
  ext i
  constructor
  · intro hi
    obtain ⟨hU,hA⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp hU).resolve_left (fun hL => hA (left hL))
  · intro hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hi,Finset.disjoint_left.mp right hi⟩

theorem restrict_left {m : ℕ} {S x y A : Cells m} (sub : S ⊆ (x ∩ A) ∪ (y \ A)) :
    S ∩ A ⊆ x ∩ A := by
  have keep : (x ∩ A) ⊆ A := Finset.inter_subset_right
  have drop : Disjoint (y \ A) A := Finset.disjoint_left.mpr (fun _ hy hA => (Finset.mem_sdiff.mp hy).2 hA)
  intro i hi
  rw [← union_left keep drop]
  exact Finset.mem_inter.mpr ⟨sub (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩

theorem restrict_right {m : ℕ} {S x y A : Cells m} (sub : S ⊆ (x ∩ A) ∪ (y \ A)) :
    S \ A ⊆ y \ A := by
  have keep : (x ∩ A) ⊆ A := Finset.inter_subset_right
  have drop : Disjoint (y \ A) A := Finset.disjoint_left.mpr (fun _ hy hA => (Finset.mem_sdiff.mp hy).2 hA)
  intro i hi
  rw [← union_right keep drop]
  exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩

noncomputable def right {m h : ℕ} (w : Fin m → Load h) (b p : Load h) (S : Cells m) :
    Finset (Cells m) := by
  classical
  exact S.powerset.filter (fun T => p + load w T = b)

@[simp] theorem mem_right {m h : ℕ} (w : Fin m → Load h) (b p : Load h) (S T : Cells m) :
    T ∈ right w b p S ↔ T ⊆ S ∧ p + load w T = b := by
  classical
  simp [right]

noncomputable def fiber {m h : ℕ} (w : Fin m → Load h) (b p : Load h) (A x y : Cells m) :
    Finset (Cells m) := by
  classical
  exact (solutions w b ((x ∩ A) ∪ (y \ A))).filter (fun S => load w (S ∩ A) = p)

theorem fiber_card {m h : ℕ} (w : Fin m → Load h) (b p : Load h) (A x y : Cells m) :
    (fiber w b p A x y).card = (solutions w p (x ∩ A)).card * (right w b p (y \ A)).card := by
  classical
  let LL := solutions w p (x ∩ A)
  let RR := right w b p (y \ A)
  suffices (fiber w b p A x y).card = (LL ×ˢ RR).card by simpa only [Finset.card_product] using this
  have stays {S} (hs : S ∈ fiber w b p A x y) : (S ∩ A,S \ A) ∈ LL ×ˢ RR := by
    obtain ⟨base,hp⟩ := Finset.mem_filter.mp hs
    obtain ⟨sub,hb⟩ := (mem_exact _ _ _ _).mp base
    refine Finset.mem_product.mpr ⟨(mem_exact _ _ _ _).mpr ⟨restrict_left sub,hp⟩, ?_⟩
    refine (mem_right _ _ _ _ _).mpr ⟨restrict_right sub, ?_⟩
    rw [← hp, split_load, hb]
  have span {z : Cells m × Cells m} (hz : z ∈ LL ×ˢ RR) :
      z.1 ∪ z.2 ∈ fiber w b p A x y ∧ ((z.1 ∪ z.2) ∩ A,(z.1 ∪ z.2) \ A) = z := by
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hz
    obtain ⟨sl,pl⟩ := (mem_exact _ _ _ _).mp hl
    obtain ⟨sr,pr⟩ := (mem_right _ _ _ _ _).mp hr
    have la : z.1 ⊆ A := sl.trans Finset.inter_subset_right
    have ra : Disjoint z.2 A := Finset.disjoint_left.mpr (fun i hi ha => (Finset.mem_sdiff.mp (sr hi)).2 ha)
    have lr : Disjoint z.1 z.2 := Finset.disjoint_left.mpr (fun i hi hj => Finset.disjoint_left.mp ra hj (la hi))
    have peL := union_left la ra
    have peR := union_right la ra
    refine ⟨Finset.mem_filter.mpr ⟨(mem_exact _ _ _ _).mpr ⟨Finset.union_subset_union sl sr,?_⟩, peL.symm ▸ pl⟩,
      Prod.ext peL peR⟩
    rw [load_union w _ _ lr,pl,pr]
  apply Finset.card_bij' (fun S _ => (S ∩ A,S \ A)) (fun z _ => z.1 ∪ z.2)
  · exact fun _ hs => stays hs
  · exact fun _ hz => (span hz).1
  · exact fun S _ => split_union S A
  · exact fun _ hz => (span hz).2

end Co61154Partition
