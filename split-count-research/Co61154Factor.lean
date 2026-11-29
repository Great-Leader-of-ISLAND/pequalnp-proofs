import PEqualNP.Co61154Partition

namespace Co61154Factor

open Co61154Partition

noncomputable def label {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A : Cells m) :
    Fin (spectrum w b A).card ≃ ↥(spectrum w b A) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (spectrum w b A))).symm

theorem label_injective {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A : Cells m) :
    Function.Injective (fun j => (label w b A j).val) := by
  intro i j eq
  exact (label w b A).injective (Subtype.ext eq)

def permitted {m : ℕ} (A x y : Cells m) : Cells m := (x ∩ A) ∪ (y \ A)

noncomputable def total {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A x y : Cells m) : ℕ :=
  (solutions w b (permitted A x y)).card

noncomputable def countL {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A x : Cells m)
    (p : Fin (spectrum w b A).card) : ℕ :=
  (solutions w (label w b A p).val (x ∩ A)).card

noncomputable def countR {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A y : Cells m)
    (p : Fin (spectrum w b A).card) : ℕ :=
  (right w b (label w b A p).val (y \ A)).card

theorem total_pos {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A x y : Cells m) :
    0 < total w b A x y ↔ ∃ S : Cells m, S ⊆ permitted A x y ∧ load w S = b := by
  simp only [total, Finset.card_pos, Finset.Nonempty, mem_exact]

theorem count_factor {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A x y : Cells m) :
    total w b A x y = ∑ j, countL w b A x j * countR w b A y j := by
  classical
  let H := spectrum w b A
  let G := solutions w b (permitted A x y)
  have maps (z : Cells m) (hz : z ∈ G) : load w (z ∩ A) ∈ H :=
    (mem_spectrum w b A _).mpr ⟨z,((mem_exact _ _ _ _).mp hz).2,rfl⟩
  let piece (p : Load h) := (solutions w p (x ∩ A)).card * (right w b p (y \ A)).card
  have sum_fibers : (∑ p ∈ H, (fiber w b p A x y).card) = G.card := by
    simpa only [G, permitted, fiber, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ)))
  calc
    total w b A x y = ∑ p ∈ H, (fiber w b p A x y).card := sum_fibers.symm
    _ = ∑ p ∈ H, piece p := by
      apply Finset.sum_congr rfl
      intro p _
      exact fiber_card w b p A x y
    _ = ∑ p : ↥H, piece p.val := (Finset.sum_coe_sort H piece).symm
    _ = ∑ j, countL w b A x j * countR w b A y j :=
      ((label w b A).sum_comp (fun p : ↥H => piece p.val)).symm

theorem positive_factor {m h : ℕ} (w : Fin m → Load h) (b : Load h) (A x y : Cells m) :
    0 < total w b A x y ↔ ∃ j, 0 < countL w b A x j ∧ 0 < countR w b A y j := by
  rw [count_factor]
  constructor
  · intro pos
    by_contra none
    push_neg at none
    have zero (j : Fin (spectrum w b A).card) : countL w b A x j * countR w b A y j = 0 := by
      by_cases hx : 0 < countL w b A x j
      · have hy : countR w b A y j = 0 := Nat.eq_zero_of_not_pos (none j hx)
        simp [hy]
      · have h : countL w b A x j = 0 := Nat.eq_zero_of_not_pos hx
        simp [h]
    simpa only [zero, Finset.sum_const_zero, Nat.lt_irrefl] using pos
  · rintro ⟨j,hx,hy⟩
    have hle : countL w b A x j * countR w b A y j ≤
        ∑ i, countL w b A x i * countR w b A y i :=
      Finset.single_le_sum (f := fun i => countL w b A x i * countR w b A y i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (Nat.mul_pos hx hy).trans_le hle

end Co61154Factor
