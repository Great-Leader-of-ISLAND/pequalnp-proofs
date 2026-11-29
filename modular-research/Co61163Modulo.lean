import PEqualNP.Co61155Probe

namespace Co61163Modulo

open Co61155Model Co61155Cut Co61155Factor Co61155Probe

def cleanBoard {n : ℕ} (D : Board n) : Board n := Finset.univ \ D

private theorem sum_modEq {α : Type*} [DecidableEq α] (M : ℕ)
    (S : Finset α) (f g : α → ℕ) :
    (∀ a ∈ S, Nat.ModEq M (f a) (g a)) →
      Nat.ModEq M (∑ a ∈ S, f a) (∑ a ∈ S, g a) := by
  induction S using Finset.induction_on with
  | empty => intro _; simp only [Finset.sum_empty]; exact Nat.ModEq.refl _
  | @insert a S ha ih =>
    intro each
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (each a (Finset.mem_insert_self _ _)).add (ih (fun _ h => each _ (Finset.mem_insert_of_mem h)))

/-- Probe and fiber arguments apply to congruences at every modulus. -/
theorem compare_mod {n : ℕ} (A B : Shore n) (X X' : Board n) (M : ℕ) :
    (∀ Y, Nat.ModEq M (entire X Y A B).card (entire X' Y A B).card) ↔
      ∀ U V, Admissible A B U V → Nat.ModEq M (pieces X U V).card (pieces X' U V).card := by
  classical
  constructor
  · intro h U V good
    obtain ⟨Y,_,reads⟩ := probes A B U V good
    simpa only [reads] using h Y
  · intro h Y
    rw [factor X, factor X']
    apply sum_modEq
    intro p hp
    exact (h p.1 p.2 ((mem_keySet A B p).mp hp)).mul_right (outerPieces Y A B p).card

end Co61163Modulo
