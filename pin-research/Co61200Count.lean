import PEqualNP.Defs

namespace Co61200Count

open scoped BigOperators

def Legal {c m q : ℕ} (view : Fin m → Finset (Fin c)) (f : Fin c → Fin q) : Prop :=
  ∀ j, Set.InjOn f (↑(view j) : Set (Fin c))

def Uses {c k q : ℕ} (port : Fin k → Fin c) (a b : Fin q) (f : Fin c → Fin q) : Prop :=
  ∀ u, f (port u) = a ∨ f (port u) = b

def wanted {k q : ℕ} (a b : Fin q) (g : Fin k → Bool) (u : Fin k) : Fin q :=
  if g u then a else b

noncomputable def changed {c k q : ℕ} (port : Fin k → Fin c) (a b : Fin q)
    (g : Fin k → Bool) (f : Fin c → Fin q) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun u => f (port u) ≠ wanted a b g u

noncomputable def assignments {c m k q : ℕ} (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (a b : Fin q) (g : Fin k → Bool) (d : ℕ) : Finset (Fin c → Fin q) := by
  classical
  exact Finset.univ.filter fun f => Legal view f ∧ Uses port a b f ∧
    (changed port a b g f).card = d

noncomputable def weight {c q : ℕ} (w : Fin c → Fin q → ℕ) (f : Fin c → Fin q) : ℕ :=
  ∏ p, w p (f p)

def coefficient (k d : ℕ) : ℕ :=
  if d % 2 ≤ k % 2 then (k / 2).choose (d / 2) else 0

theorem mem_assignments {c m k q : ℕ} {view : Fin m → Finset (Fin c)}
    {port : Fin k → Fin c} {a b : Fin q} {g : Fin k → Bool} {d : ℕ} {f : Fin c → Fin q} :
    f ∈ assignments view port a b g d ↔
      Legal view f ∧ Uses port a b f ∧ (changed port a b g f).card = d := by
  classical
  simp [assignments]

theorem base_eq {c m k q : ℕ} {view : Fin m → Finset (Fin c)}
    {port : Fin k → Fin c} {a b : Fin q} {g : Fin k → Bool} {f : Fin c → Fin q}
    (hf : f ∈ assignments view port a b g 0) (u : Fin k) :
    f (port u) = wanted a b g u := by
  have h := Finset.card_eq_zero.mp (mem_assignments.mp hf).2.2
  by_contra ne
  have member : u ∈ changed port a b g f := by
    classical
    simp [changed,ne]
  rw [h] at member
  exact Finset.notMem_empty _ member

theorem weight_preserved {c q : ℕ} (w : Fin c → Fin q → ℕ) {f f' : Fin c → Fin q}
    (h : ∀ p, w p (f' p) = w p (f p)) : weight w f' = weight w f := by
  exact Finset.prod_congr rfl fun p _ => h p

theorem from_map {α : Type*} [DecidableEq α] {S T : Finset α} {n : ℕ}
    (w : α → ℕ) (encode : α × Fin n → α)
    (into : Set.MapsTo encode ↑(S ×ˢ (Finset.univ : Finset (Fin n))) ↑T)
    (inj : Set.InjOn encode ↑(S ×ˢ (Finset.univ : Finset (Fin n))))
    (same : ∀ x ∈ S ×ˢ (Finset.univ : Finset (Fin n)), w (encode x) = w x.1) :
    (∑ a ∈ S, w a) * n ≤ ∑ a ∈ T, w a := by
  classical
  let P := S ×ˢ (Finset.univ : Finset (Fin n))
  have contained : P.image encode ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact into hx
  calc
    _ = ∑ x ∈ P, w x.1 := by
      change (∑ a ∈ S, w a) * n = ∑ x ∈ S ×ˢ (Finset.univ : Finset (Fin n)), w x.1
      rw [Finset.sum_product, Finset.sum_mul]
      simp [nsmul_eq_mul, Nat.mul_comm]
    _ = ∑ x ∈ P, w (encode x) := (Finset.sum_congr rfl same).symm
    _ = ∑ y ∈ P.image encode, w y := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg contained fun _ _ _ => Nat.zero_le _

end Co61200Count
