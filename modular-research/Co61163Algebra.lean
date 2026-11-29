import PEqualNP.Defs

namespace Co61163Algebra

theorem weighted_iff {M k a b : ℕ} (hM : 0 < M) :
    Nat.ModEq M (k * a) (k * b) ↔ Nat.ModEq (M / Nat.gcd M k) a b := by
  constructor
  · exact Nat.ModEq.cancel_left_div_gcd hM
  · intro h
    have scaled := Nat.ModEq.mul_left' (Nat.gcd M k) h
    rw [Nat.mul_comm (Nat.gcd M k) (M / Nat.gcd M k),
      Nat.div_mul_cancel (Nat.gcd_dvd_left M k)] at scaled
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_right M k
    have hfactor : d * Nat.gcd M k = k := (Nat.mul_comm _ _).trans hd.symm
    simpa only [← Nat.mul_assoc, hfactor] using
      Nat.ModEq.mul_left d scaled

theorem lift_multiple {M k a b l : ℕ} (hM : 0 < M) (hkl : k ∣ l)
    (h : Nat.ModEq (M / Nat.gcd M k) a b) : Nat.ModEq M (l * a) (l * b) := by
  have base : Nat.ModEq M (k * a) (k * b) := (weighted_iff hM).mpr h
  obtain ⟨d, hd⟩ := hkl
  have hfactor : d * k = l := (Nat.mul_comm _ _).trans hd.symm
  simpa only [← Nat.mul_assoc, hfactor] using
    Nat.ModEq.mul_left d base

theorem lift_signed {M k a b l : ℕ} (hM : 0 < M) (hkl : k ∣ l)
    (h : Nat.ModEq (M / Nat.gcd M k) a b) (z : ℤ) :
    Int.ModEq (M : ℤ) (z * ((l * a : ℕ) : ℤ)) (z * ((l * b : ℕ) : ℤ)) :=
  Int.ModEq.mul_left z (Int.natCast_modEq_iff.mpr (lift_multiple hM hkl h))

end Co61163Algebra
