import PEqualNP.Defs

namespace Co61154Det

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A permutation that increases every load coordinate must fix every index. -/
theorem perm_eq_one (load : ι → κ → ℕ) (inj : Function.Injective load)
    (p : Equiv.Perm ι) (growth : ∀ i k, load i k ≤ load (p i) k) : p = 1 := by
  apply Equiv.ext
  intro i
  change p i = i
  apply inj
  funext k
  by_contra ne
  have strict : load i k < load (p i) k :=
    lt_of_le_of_ne (growth i k) (fun e => ne e.symm)
  have sumlt : (∑ z, load z k) < ∑ z, load (p z) k :=
    Finset.sum_lt_sum (fun z _ => growth z k) ⟨i, Finset.mem_univ _, strict⟩
  have fixedSum : (∑ z, load (p z) k) = ∑ z, load z k :=
    p.sum_comp (fun z => load z k)
  exact (ne_of_lt sumlt) fixedSum.symm

/-- The diagonal contributes one to the determinant; any other nonzero term
would give a nonidentity permutation increasing all load coordinates. -/
theorem det_one (M : Matrix ι ι ℤ) (load : ι → κ → ℕ) (inj : Function.Injective load)
    (diag : ∀ i, M i i = 1) (below : ∀ i j, M i j ≠ 0 → ∀ k, load j k ≤ load i k) :
    M.det = 1 := by
  classical
  have vanish (p : Equiv.Perm ι) (nonid : p ≠ 1) : (∏ i, M (p i) i) = 0 := by
    by_contra nonzero
    apply nonid
    apply perm_eq_one load inj p
    intro i k
    refine below (p i) i ?_ k
    intro hz
    exact nonzero (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  rw [Matrix.det_apply]
  calc
    _ = Equiv.Perm.sign (1 : Equiv.Perm ι) • (∏ i, M ((1 : Equiv.Perm ι) i) i) := by
      apply Finset.sum_eq_single (1 : Equiv.Perm ι)
      · intro p _ nonid
        rw [vanish p nonid, smul_zero]
      · simp
    _ = 1 := by simp [diag]

end Co61154Det
