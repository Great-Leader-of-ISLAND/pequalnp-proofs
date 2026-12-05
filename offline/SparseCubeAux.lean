import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace SparseCubeRD
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The reduced homogeneous quadratic vanishes only at the origin modulo 11. -/
private theorem quadraticMod11 :
    ∀ a b : ZMod 11, 2 * a ^ 2 - 5 * a * b + 6 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide +kernel

/-- The final quadratic constraint in the distinct-`S` branch has no rational root. -/
theorem noRationalRoot (x : ℚ) :
    (17669503985435881075 : ℚ) * x ^ 2 -
      11677408853106621058 * x + 1929338843037258043 ≠ 0 := by
  intro h
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hr :
      (17669503985435881075 : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) ^ 2 -
        11677408853106621058 * ((x.num : ℚ) / (x.den : ℚ)) + 1929338843037258043 = 0 := by
    simpa only [Rat.num_div_den] using h
  have hc :
      (17669503985435881075 : ℚ) * (x.num : ℚ) ^ 2 -
        11677408853106621058 * (x.num : ℚ) * (x.den : ℚ) +
        1929338843037258043 * (x.den : ℚ) ^ 2 = 0 := by
    calc
      _ = (x.den : ℚ) ^ 2 *
          ((17669503985435881075 : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) ^ 2 -
            11677408853106621058 * ((x.num : ℚ) / (x.den : ℚ)) + 1929338843037258043) := by
        field_simp [hd] <;> ring
      _ = 0 := by rw [hr, mul_zero]
  have hi :
      (17669503985435881075 : ℤ) * x.num ^ 2 -
        11677408853106621058 * x.num * (x.den : ℤ) +
        1929338843037258043 * (x.den : ℤ) ^ 2 = 0 := by
    exact_mod_cast hc
  have hm := congrArg (fun n : ℤ => (n : ZMod 11)) hi
  push_cast at hm
  have hA : (17669503985435881075 : ZMod 11) = 2 := by decide
  have hB : (11677408853106621058 : ZMod 11) = 5 := by decide
  have hC : (1929338843037258043 : ZMod 11) = 6 := by decide
  rw [hA, hB, hC] at hm
  have hz := quadraticMod11 (x.num : ZMod 11) (x.den : ZMod 11) hm
  have hn : (11 : ℤ) ∣ x.num := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num 11).mp hz.1
  have hn' : 11 ∣ x.num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hn
  have hd' : 11 ∣ x.den := (ZMod.natCast_eq_zero_iff x.den 11).mp hz.2
  have hG := Nat.dvd_gcd hn' hd'
  rw [x.reduced.gcd_eq_one] at hG
  exact (by decide : ¬ (11 : ℕ) ∣ 1) hG

/-- The cubic jet scaled by `(2*n+9)!/216`, for indices up to six.
The polynomial coefficients expand the triples of recurrence terms
`h₀ = 1`, `h₁ = s`, `hⱼ = s*hⱼ₋₁ - p*hⱼ₋₂`. -/
def distinctScaledJet (n : ℕ) (s p : ℚ) : ℚ :=
  match n with
  | 0 => 1680
  | 1 => 27720 * s
  | 2 => 319176 * s^2 - 102960 * p
  | 3 => 3219216 * s^3 - 2762760 * s * p
  | 4 => 30614688 * s^4 - 47269248 * s^2 * p + 7743840 * p^2
  | 5 => 283095288 * s^5 - 661354128 * s^3 * p + 283025520 * s * p^2
  | 6 => 2582059416 * s^6 - 8269011888 * s^4 * p + 6273833136 * s^2 * p^2 - 656284320 * p^3
  | _ => 0

-- Each quotient below certifies the remainder modulo s^3 - s^2 + e*s - d.
-- The successive quadratic coefficients give a, then b, then d, then an
-- obstruction on the rational elementary symmetric function e.
private theorem distinctRemainder3 (a b e d : ℚ) :
    ∃ A B : ℚ, ∀ s : ℚ, s^3 - s^2 + e*s - d = 0 →
      distinctScaledJet 3 s ((31/10)*s^2 + a*s + b) =
        A + B*s + (-2762760 * (a + 89/46))*s^2 := by
  refine ⟨-5345340 * d,
    -2762760 * b + 5345340 * e, ?_⟩
  intro s hs
  simp only [distinctScaledJet]
  linear_combination (-5345340) * hs

private theorem distinctRemainder4 (b e d : ℚ) :
    ∃ A B : ℚ, ∀ s : ℚ, s^3 - s^2 + e*s - d = 0 →
      distinctScaledJet 4 s ((31/10)*s^2 + (-89/46)*s + b) =
        A + B*s + (742560 * (b - (1739173/92575 - (5589/100)*e)))*s^2 := by
  refine ⟨7743840 * b^2 - (4937912616 / 115) * d,
    -(689201760 / 23) * b + (4937912616 / 115) * e - (207508392 / 5) * d, ?_⟩
  intro s hs
  simp only [distinctScaledJet]
  linear_combination (-(207508392 / 5) * s - (4937912616 / 115)) * hs

private theorem distinctRemainder5 (e d : ℚ) :
    ∃ A B : ℚ, ∀ s : ℚ, s^3 - s^2 + e*s - d = 0 →
      distinctScaledJet 5 s ((31/10)*s^2 + (-89/46)*s + (1739173/92575 - (5589/100)*e)) =
        A + B*s + ((4763863692 / 5) * (d - (2781751458/19384890245 - (242953/747845)*e)))*s^2 := by
  refine ⟨-(1551578191596 / 25) * e * d + (1892060202011688 / 92575) * d,
    (118268463573279 / 125) * e^2 - (284567839542271584 / 462875) * e
          - (133713546444 / 115) * d + (171214744359164333616 / 1714026125), ?_⟩
  intro s hs
  simp only [distinctScaledJet]
  linear_combination ((4763863692 / 5) * s^2 - (133713546444 / 115) * s - (1551578191596 / 25) * e
         + (1892060202011688 / 92575)) * hs

private theorem distinctRemainder6 (e : ℚ) :
    ∃ A B : ℚ, ∀ s : ℚ, s^3 - s^2 + e*s - (2781751458/19384890245 - (242953/747845)*e) = 0 →
      distinctScaledJet 6 s ((31/10)*s^2 + (-89/46)*s + (1739173/92575 - (5589/100)*e)) =
        A + B*s + ((15504 / 227475752875) * (17669503985435881075*e^2 - 11677408853106621058*e + 1929338843037258043))*s^2 := by
  refine ⟨(716101155283060413 / 6250) * e^3 - (1151830058522278415325451836 / 9987002571875) * e^2
          + (10012518878091626004045847668756 / 258873093665571875) * e
          - (28996937267573828711134327902864192 / 6710249460905288571875),
    (170313727616959765047 / 13354375) * e^2
          - (2899580795982084136985904 / 346158754375) * e
          + (1763010043040687523981392376 / 1281825867450625), ?_⟩
  intro s hs
  simp only [distinctScaledJet]
  linear_combination ((442207320576 / 25) * s^3 - (2854466854932 / 575) * s^2 - (84006586816698 / 125) * s * e
         + (14258463419186292 / 66125) * s - (339727177191211986 / 534175) * e
         + (2915125203362377262256 / 13846350175)) * hs

private theorem distinctCubicRoots (x y z : ℚ) (h : x + y + z = 1) :
    ∀ s : ℚ, s = x ∨ s = y ∨ s = z →
      s^3 - s^2 + (x*y + x*z + y*z)*s - x*y*z = 0 := by
  intro s hs
  have hf : (s-x)*(s-y)*(s-z) = 0 := by
    rcases hs with rfl | rfl | rfl <;> simp
  linear_combination hf + s^2 * h

private theorem distinctWeightQuadratic
    (x y z a b c : ℚ) (u v w : ℝ)
    (h0 : u + v + w = 0)
    (h1 : u*(x : ℝ) + v*(y : ℝ) + w*(z : ℝ) = 0)
    (h2 : u*(x : ℝ)^2 + v*(y : ℝ)^2 + w*(z : ℝ)^2 ≠ 0)
    (h : u*((a+b*x+c*x^2 : ℚ) : ℝ) +
         v*((a+b*y+c*y^2 : ℚ) : ℝ) +
         w*((a+b*z+c*z^2 : ℚ) : ℝ) = 0) : c = 0 := by
  push_cast at h
  have hc : (c : ℝ) * (u*(x : ℝ)^2 + v*(y : ℝ)^2 + w*(z : ℝ)^2) = 0 := by
    linear_combination h - (a : ℝ)*h0 - (b : ℝ)*h1
  have hc' : (c : ℝ) = 0 := (mul_eq_zero.mp hc).resolve_right h2
  exact_mod_cast hc'

private theorem distinctJetTwo (s p : ℚ) :
    distinctScaledJet 2 s p = -102960 * (p - (31/10)*s^2) := by
  simp only [distinctScaledJet]
  ring

/-- Pairwise distinct rational S with sum one cannot kill all seven scaled jets
with a nonzero real weight triple. -/
theorem distinctNormalized
    (x y z pU pV pW : ℚ) (u v w : ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hs : x + y + z = 1)
    (hjet : ∀ n : ℕ, n ≤ 6 →
      u*(distinctScaledJet n x pU : ℝ) +
      v*(distinctScaledJet n y pV : ℝ) +
      w*(distinctScaledJet n z pW : ℝ) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have h0 : u + v + w = 0 := by
    have h := hjet 0 (by decide)
    norm_num [distinctScaledJet] at h
    linear_combination (1/1680 : ℝ) * h
  have h1 : u*(x : ℝ) + v*(y : ℝ) + w*(z : ℝ) = 0 := by
    have h := hjet 1 (by decide)
    simp only [distinctScaledJet] at h
    push_cast at h
    linear_combination (1/27720 : ℝ) * h
  have hw0 : w = 0 := by
    by_contra hw
    have h2 : u*(x : ℝ)^2 + v*(y : ℝ)^2 + w*(z : ℝ)^2 ≠ 0 := by
      intro h
      have hzxy : w * ((z : ℝ) - (x : ℝ)) * ((z : ℝ) - (y : ℝ)) = 0 := by
        linear_combination h - ((x : ℝ) + (y : ℝ))*h1 + ((x : ℝ)*(y : ℝ))*h0
      have hzx' : (z : ℝ) ≠ (x : ℝ) := by exact_mod_cast hxz.symm
      have hzy' : (z : ℝ) ≠ (y : ℝ) := by exact_mod_cast hyz.symm
      exact (mul_ne_zero (mul_ne_zero hw (sub_ne_zero.mpr hzx'))
        (sub_ne_zero.mpr hzy')) hzxy
    let fx : ℚ := pU - (31/10)*x^2
    let fy : ℚ := pV - (31/10)*y^2
    let fz : ℚ := pW - (31/10)*z^2
    have hf : u*(fx : ℝ) + v*(fy : ℝ) + w*(fz : ℝ) = 0 := by
      have h := hjet 2 (by decide)
      simp only [distinctJetTwo] at h
      change u*((-102960*fx : ℚ) : ℝ) + v*((-102960*fy : ℚ) : ℝ) +
        w*((-102960*fz : ℚ) : ℝ) = 0 at h
      push_cast at h
      linear_combination (-1/102960 : ℝ) * h
    let a : ℚ := (fy-fx)/(y-x)
    let b : ℚ := fx-a*x
    have ha : a*(y-x) = fy-fx :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.symm)
    have hfx : fx = a*x+b := by
      dsimp [b]
      ring
    have hfy : fy = a*y+b := by
      dsimp [b]
      linear_combination -ha
    have hfz : fz = a*z+b := by
      rw [hfx, hfy] at hf
      push_cast at hf
      have hz : w*((fz : ℝ) - ((a : ℝ)*(z : ℝ) + (b : ℝ))) = 0 := by
        linear_combination hf - (a : ℝ)*h1 - (b : ℝ)*h0
      have hz' : (fz : ℝ) = (a : ℝ)*(z : ℝ) + (b : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw)
      exact_mod_cast hz'
    have hpU : pU = (31/10)*x^2 + a*x + b := by
      dsimp [fx] at hfx
      linear_combination hfx
    have hpV : pV = (31/10)*y^2 + a*y + b := by
      dsimp [fy] at hfy
      linear_combination hfy
    have hpW : pW = (31/10)*z^2 + a*z + b := by
      dsimp [fz] at hfz
      linear_combination hfz
    let e : ℚ := x*y + x*z + y*z
    let d : ℚ := x*y*z
    have hx : x^3 - x^2 + e*x - d = 0 := distinctCubicRoots x y z hs x (Or.inl rfl)
    have hy : y^3 - y^2 + e*y - d = 0 := distinctCubicRoots x y z hs y (Or.inr (Or.inl rfl))
    have hz : z^3 - z^2 + e*z - d = 0 := distinctCubicRoots x y z hs z (Or.inr (Or.inr rfl))
    obtain ⟨a3, b3, r3⟩ := distinctRemainder3 a b e d
    have h3 := hjet 3 (by decide)
    rw [hpU, hpV, hpW, r3 x hx, r3 y hy, r3 z hz] at h3
    have c3 := distinctWeightQuadratic x y z a3 b3 _ u v w h0 h1 h2 h3
    have ha' : a = -89/46 := by
      linear_combination (-1/2762760 : ℚ) * c3
    rw [ha'] at hpU hpV hpW
    obtain ⟨a4, b4, r4⟩ := distinctRemainder4 b e d
    have h4 := hjet 4 (by decide)
    rw [hpU, hpV, hpW, r4 x hx, r4 y hy, r4 z hz] at h4
    have c4 := distinctWeightQuadratic x y z a4 b4 _ u v w h0 h1 h2 h4
    have hb' : b = 1739173/92575 - (5589/100)*e := by
      linear_combination (1/742560 : ℚ) * c4
    rw [hb'] at hpU hpV hpW
    obtain ⟨a5, b5, r5⟩ := distinctRemainder5 e d
    have h5 := hjet 5 (by decide)
    rw [hpU, hpV, hpW, r5 x hx, r5 y hy, r5 z hz] at h5
    have c5 := distinctWeightQuadratic x y z a5 b5 _ u v w h0 h1 h2 h5
    have hd' : d = 2781751458/19384890245 - (242953/747845)*e := by
      linear_combination (5/4763863692 : ℚ) * c5
    rw [hd'] at hx hy hz
    obtain ⟨a6, b6, r6⟩ := distinctRemainder6 e
    have h6 := hjet 6 (by decide)
    rw [hpU, hpV, hpW, r6 x hx, r6 y hy, r6 z hz] at h6
    have c6 := distinctWeightQuadratic x y z a6 b6 _ u v w h0 h1 h2 h6
    apply noRationalRoot e
    linear_combination (227475752875/15504 : ℚ) * c6
  have huv : u*((x : ℝ) - (y : ℝ)) = 0 := by
    rw [hw0] at h0 h1
    linear_combination h1 - (y : ℝ)*h0
  have hxy' : (x : ℝ) ≠ (y : ℝ) := by exact_mod_cast hxy
  have hu : u = 0 := (mul_eq_zero.mp huv).resolve_right (sub_ne_zero.mpr hxy')
  have hv : v = 0 := by simpa [hu, hw0] using h0
  exact ⟨hu, hv, hw0⟩

/-- For three weighted abscissae, moments through degree two determine
the weighted evaluation of every function, including repeated abscissae. -/
theorem threeAtomCombination {ι : Type*} (a : ι → ℝ) (ha : Function.Injective a)
    (x y z : ι) (u v w : ℝ) (f : ι → ℝ)
    (h₀ : u + v + w = 0)
    (h₁ : u * a x + v * a y + w * a z = 0)
    (h₂ : u * (a x) ^ 2 + v * (a y) ^ 2 + w * (a z) ^ 2 = 0) :
    u * f x + v * f y + w * f z = 0 := by
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      linear_combination f x * h₀
    · have hw' : w * (a z - a x) = 0 := by
        linear_combination h₁ - a x * h₀
      have hw : w = 0 := (mul_eq_zero.mp hw').resolve_right (sub_ne_zero.mpr (fun h => hxz ((ha h).symm)))
      linear_combination f x * h₀ + (f z - f x) * hw
  · by_cases hxz : x = z
    · subst z
      have hv' : v * (a y - a x) = 0 := by
        linear_combination h₁ - a x * h₀
      have hv : v = 0 := (mul_eq_zero.mp hv').resolve_right (sub_ne_zero.mpr (fun h => hxy ((ha h).symm)))
      linear_combination f x * h₀ + (f y - f x) * hv
    · by_cases hyz : y = z
      · subst z
        have hu' : u * (a x - a y) = 0 := by
          linear_combination h₁ - a y * h₀
        have hu : u = 0 := (mul_eq_zero.mp hu').resolve_right (sub_ne_zero.mpr (fun h => hxy (ha h)))
        linear_combination f y * h₀ + (f x - f y) * hu
      · have hu' : u * (a x - a y) * (a x - a z) = 0 := by
          linear_combination h₂ - (a y + a z) * h₁ + a y * a z * h₀
        have hv' : v * (a y - a x) * (a y - a z) = 0 := by
          linear_combination h₂ - (a x + a z) * h₁ + a x * a z * h₀
        have hu'' : u * (a x - a y) = 0 :=
          (mul_eq_zero.mp hu').resolve_right (sub_ne_zero.mpr (fun h => hxz (ha h)))
        have hv'' : v * (a y - a x) = 0 :=
          (mul_eq_zero.mp hv').resolve_right (sub_ne_zero.mpr (fun h => hyz (ha h)))
        have hu : u = 0 :=
          (mul_eq_zero.mp hu'').resolve_right (sub_ne_zero.mpr (fun h => hxy (ha h)))
        have hv : v = 0 :=
          (mul_eq_zero.mp hv'').resolve_right (sub_ne_zero.mpr (fun h => hxy ((ha h).symm)))
        linear_combination f z * h₀ + (f x - f z) * hu + (f y - f z) * hv

/-- Separate the singleton group when only the first two abscissae agree. -/
theorem twoAtomWeights (x y u v w : ℝ) (hxy : x ≠ y)
    (h₀ : u + v + w = 0) (h₁ : u * x + v * x + w * y = 0) :
    u + v = 0 ∧ w = 0 := by
  have hw' : w * (y - x) = 0 := by
    linear_combination h₁ - x * h₀
  have hw : w = 0 := (mul_eq_zero.mp hw').resolve_right (sub_ne_zero.mpr hxy.symm)
  exact ⟨by linear_combination h₀ - hw, hw⟩

/-- At fixed S, jets 0, 2 and 4 kill the whole combination of shapes.
The conclusion allows an arbitrary evaluation of each surviving P group. -/
theorem sameS_all_jet (s p q r : ℚ) (u v w : ℝ)
    (h₀ : u * (distinctScaledJet 0 s p : ℝ) +
      v * (distinctScaledJet 0 s q : ℝ) + w * (distinctScaledJet 0 s r : ℝ) = 0)
    (h₂ : u * (distinctScaledJet 2 s p : ℝ) +
      v * (distinctScaledJet 2 s q : ℝ) + w * (distinctScaledJet 2 s r : ℝ) = 0)
    (h₄ : u * (distinctScaledJet 4 s p : ℝ) +
      v * (distinctScaledJet 4 s q : ℝ) + w * (distinctScaledJet 4 s r : ℝ) = 0)
    (f : ℚ → ℝ) :
    u * f p + v * f q + w * f r = 0 := by
  simp only [distinctScaledJet] at h₀ h₂ h₄
  push_cast at h₀ h₂ h₄
  have hsum : u + v + w = 0 := by
    linear_combination h₀ / 1680
  have hp : u * (p : ℝ) + v * (q : ℝ) + w * (r : ℝ) = 0 := by
    linear_combination (319176 * (s : ℝ) ^ 2 * hsum - h₂) / 102960
  have hp₂ : u * (p : ℝ) ^ 2 + v * (q : ℝ) ^ 2 + w * (r : ℝ) ^ 2 = 0 := by
    linear_combination (h₄ - 30614688 * (s : ℝ) ^ 4 * hsum +
      47269248 * (s : ℝ) ^ 2 * hp) / 7743840
  have hinj : Function.Injective (fun x : ℚ => (x : ℝ)) := by
    intro a b hab
    change (a : ℝ) = (b : ℝ) at hab
    exact_mod_cast hab
  exact threeAtomCombination _ hinj p q r u v w f hsum hp hp₂

/-- Each individual P group has zero total weight when the fixed-S jets vanish. -/
theorem sameS_grouped_weights (s p q r d : ℚ) (u v w : ℝ)
    (h : ∀ n : ℕ, n ≤ 4 →
      u * (distinctScaledJet n s p : ℝ) + v * (distinctScaledJet n s q : ℝ) +
        w * (distinctScaledJet n s r : ℝ) = 0) :
    (if p = d then u else 0) + (if q = d then v else 0) +
      (if r = d then w else 0) = 0 := by
  have hg := sameS_all_jet s p q r u v w
    (h 0 (by decide)) (h 2 (by decide)) (h 4 (by decide))
    (fun x => if x = d then (1 : ℝ) else 0)
  by_cases hp : p = d <;> by_cases hq : q = d <;> by_cases hr : r = d <;>
    simpa [hp, hq, hr] using hg

/-- A nonzero evaluation of a fixed-S combination forces a nonzero jet
at an index at most four, corresponding to degree at most 9 + 2*4. -/
theorem sameS_nonzero_jet (s p q r : ℚ) (u v w : ℝ) (f : ℚ → ℝ)
    (hf : u * f p + v * f q + w * f r ≠ 0) :
    ∃ n : ℕ, n ≤ 4 ∧
      u * (distinctScaledJet n s p : ℝ) + v * (distinctScaledJet n s q : ℝ) +
        w * (distinctScaledJet n s r : ℝ) ≠ 0 := by
  by_contra h
  have hz (n : ℕ) (hn : n ≤ 4) :
      u * (distinctScaledJet n s p : ℝ) + v * (distinctScaledJet n s q : ℝ) +
        w * (distinctScaledJet n s r : ℝ) = 0 := by
    by_contra hne
    exact h ⟨n, hn, hne⟩
  exact hf (sameS_all_jet s p q r u v w
    (hz 0 (by decide)) (hz 2 (by decide)) (hz 4 (by decide)) f)

/-- With two distinct S groups, the singleton weight vanishes and the
remaining two atoms are decided by jets 0 and 2 at their common S. -/
theorem twoS_all_jet (s t p q r : ℚ) (u v w : ℝ) (hst : s ≠ t)
    (h₀ : u * (distinctScaledJet 0 s p : ℝ) +
      v * (distinctScaledJet 0 s q : ℝ) + w * (distinctScaledJet 0 t r : ℝ) = 0)
    (h₁ : u * (distinctScaledJet 1 s p : ℝ) +
      v * (distinctScaledJet 1 s q : ℝ) + w * (distinctScaledJet 1 t r : ℝ) = 0)
    (h₂ : u * (distinctScaledJet 2 s p : ℝ) +
      v * (distinctScaledJet 2 s q : ℝ) + w * (distinctScaledJet 2 t r : ℝ) = 0)
    (f : ℚ → ℚ → ℝ) :
    u * f s p + v * f s q + w * f t r = 0 := by
  simp only [distinctScaledJet] at h₀ h₁ h₂
  push_cast at h₀ h₁ h₂
  have hsum : u + v + w = 0 := by
    linear_combination h₀ / 1680
  have hs : u * (s : ℝ) + v * (s : ℝ) + w * (t : ℝ) = 0 := by
    linear_combination h₁ / 27720
  have hst' : (s : ℝ) ≠ (t : ℝ) := by exact_mod_cast hst
  obtain ⟨huv, hw⟩ := twoAtomWeights (s : ℝ) (t : ℝ) u v w hst' hsum hs
  rw [hw, zero_mul, add_zero] at h₂ ⊢
  have hp : u * (p : ℝ) + v * (q : ℝ) = 0 := by
    linear_combination (319176 * (s : ℝ) ^ 2 * huv - h₂) / 102960
  by_cases hpq : p = q
  · subst q
    linear_combination f s p * huv
  · have hpq' : (p : ℝ) ≠ (q : ℝ) := by exact_mod_cast hpq
    have hv' : v * ((q : ℝ) - (p : ℝ)) = 0 := by
      linear_combination hp - (p : ℝ) * huv
    have hv : v = 0 := (mul_eq_zero.mp hv').resolve_right (sub_ne_zero.mpr hpq'.symm)
    linear_combination f s p * huv + (f s q - f s p) * hv

/-- Conditional dispatcher, allowing a distinct-S result proved in a separate
block. The repeated-S branches require at most jet 4. -/
theorem aggregate_normalized_all
    (distinctCase : ∀ (x y z p q r : ℚ) (u v w : ℝ),
      x ≠ y → x ≠ z → y ≠ z → x + y + z = 1 →
      (∀ n : ℕ, n ≤ 6 →
        u * (distinctScaledJet n x p : ℝ) + v * (distinctScaledJet n y q : ℝ) +
          w * (distinctScaledJet n z r : ℝ) = 0) →
      u = 0 ∧ v = 0 ∧ w = 0)
    (x y z p q r : ℚ) (u v w : ℝ) (hs : x + y + z = 1)
    (h : ∀ n : ℕ, n ≤ 6 →
      u * (distinctScaledJet n x p : ℝ) + v * (distinctScaledJet n y q : ℝ) +
        w * (distinctScaledJet n z r : ℝ) = 0)
    (f : ℚ → ℚ → ℝ) :
    u * f x p + v * f y q + w * f z r = 0 := by
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      exact sameS_all_jet x p q r u v w
        (h 0 (by decide)) (h 2 (by decide)) (h 4 (by decide)) (f x)
    · exact twoS_all_jet x z p q r u v w hxz
        (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) f
  · by_cases hxz : x = z
    · subst z
      have h' (n : ℕ) (hn : n ≤ 6) :
          u * (distinctScaledJet n x p : ℝ) + w * (distinctScaledJet n x r : ℝ) +
            v * (distinctScaledJet n y q : ℝ) = 0 := by
        simpa only [add_comm, add_left_comm, add_assoc] using h n hn
      have hcancel := twoS_all_jet x y p r q u w v hxy
        (h' 0 (by decide)) (h' 1 (by decide)) (h' 2 (by decide)) f
      simpa only [add_comm, add_left_comm, add_assoc] using hcancel
    · by_cases hyz : y = z
      · subst z
        have h' (n : ℕ) (hn : n ≤ 6) :
            v * (distinctScaledJet n y q : ℝ) + w * (distinctScaledJet n y r : ℝ) +
              u * (distinctScaledJet n x p : ℝ) = 0 := by
          simpa only [add_comm, add_left_comm, add_assoc] using h n hn
        have hcancel := twoS_all_jet y x q r p v w u (fun heq => hxy heq.symm)
          (h' 0 (by decide)) (h' 1 (by decide)) (h' 2 (by decide)) f
        simpa only [add_comm, add_left_comm, add_assoc] using hcancel
      · obtain ⟨hu, hv, hw⟩ := distinctCase x y z p q r u v w hxy hxz hyz hs h
        simp [hu, hv, hw]

-- Euler moments and their vanishing lemma from the Apache-2.0 L-gct-234 proof
-- by Aargau (open-goat/pequalnp-proofs #23576).
open Polynomial

def euler (z : ℝ) (P : ℝ[X]) : ℝ[X] := X * derivative P - C z * P

def moment (z r : ℝ) : ℕ → ℝ[X] → ℝ
  | 0, P => P.eval r
  | n+1, P => moment z r n (euler z P)

theorem euler_add (z : ℝ) (P Q : ℝ[X]) : euler z (P+Q) = euler z P + euler z Q := by
  simp only [euler, map_add, mul_add]
  ring

theorem euler_C_mul (z t : ℝ) (P : ℝ[X]) : euler z (C t * P) = C t * euler z P := by
  simp only [euler, derivative_C_mul]
  ring

theorem moment_add (z r : ℝ) (n : ℕ) (P Q : ℝ[X]) :
    moment z r n (P+Q) = moment z r n P + moment z r n Q := by
  induction n generalizing P Q with
  | zero => simp [moment]
  | succ n ih => simp only [moment, euler_add, ih]

theorem moment_C_mul (z r : ℝ) (n : ℕ) (t : ℝ) (P : ℝ[X]) :
    moment z r n (C t * P) = t * moment z r n P := by
  induction n generalizing P with
  | zero => simp [moment]
  | succ n ih => simp only [moment, euler_C_mul, ih]

theorem euler_term (z t : ℝ) (k : ℕ) :
    euler z (C t * X^k) = C ((k:ℝ)-z) * (C t * X^k) := by
  cases k with
  | zero => simp [euler]
  | succ k =>
    rw [euler, derivative_C_mul_X_pow]
    simp only [Nat.add_one_sub_one, pow_succ,
      Nat.cast_succ, map_sub, map_add, map_mul, map_one]
    ring

theorem moment_term (z r t : ℝ) (k n : ℕ) :
    moment z r n (C t * X^k) = t * r^k * ((k:ℝ)-z)^n := by
  induction n with
  | zero => simp [moment]
  | succ n ih => rw [moment, euler_term, moment_C_mul, ih, pow_succ]; ring

theorem moment_eq_zero_of_dvd {P : ℝ[X]} (z r : ℝ) (n : ℕ)
    (h : (X - C r)^(n+1) ∣ P) : moment z r n P = 0 := by
  induction n generalizing P with
  | zero =>
    have h' : X - C r ∣ P := by simpa using h
    simpa [moment, Polynomial.IsRoot] using (dvd_iff_isRoot.mp h')
  | succ n ih =>
    apply ih
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
    · apply dvd_mul_of_dvd_right
      exact (pow_dvd_pow (X - C r) (by omega : n+1 ≤ n+1+1)).trans h

theorem moment_eq_zero_of_lt_rootMultiplicity (z r : ℝ) (P : ℝ[X]) {n : ℕ}
    (h : n < P.rootMultiplicity r) : moment z r n P = 0 :=
  moment_eq_zero_of_dvd z r n
    ((pow_dvd_pow (X-C r) h).trans (P.pow_rootMultiplicity_dvd r))

structure SymmetricShape where
  lowOuter : ℕ
  lowInner : ℕ
  highInner : ℕ
  highOuter : ℕ
  u : ℚ
  v : ℚ

def SymmetricShape.centered (d : SymmetricShape) (z : ℚ) : Prop :=
  (d.lowOuter : ℚ) = z - d.v ∧ (d.lowInner : ℚ) = z - d.u ∧
  (d.highInner : ℚ) = z + d.u ∧ (d.highOuter : ℚ) = z + d.v

def SymmetricShape.poly (d : SymmetricShape) : ℝ[X] :=
  C (-(d.u : ℝ)) * X^d.lowOuter + C (d.v : ℝ) * X^d.lowInner +
    C (-(d.v : ℝ)) * X^d.highInner + C (d.u : ℝ) * X^d.highOuter

def formalCubeMoment (n : ℕ) (u v : ℝ) : ℝ :=
  ((1 : ℝ) * (-u) * (-u) * (-u)) * ((-v) + (-v) + (-v))^n +
  ((3 : ℝ) * (-u) * (-u) * v) * ((-v) + (-v) + (-u))^n +
  ((3 : ℝ) * (-u) * (-u) * (-v)) * ((-v) + (-v) + u)^n +
  ((3 : ℝ) * (-u) * (-u) * u) * ((-v) + (-v) + v)^n +
  ((3 : ℝ) * (-u) * v * v) * ((-v) + (-u) + (-u))^n +
  ((6 : ℝ) * (-u) * v * (-v)) * ((-v) + (-u) + u)^n +
  ((6 : ℝ) * (-u) * v * u) * ((-v) + (-u) + v)^n +
  ((3 : ℝ) * (-u) * (-v) * (-v)) * ((-v) + u + u)^n +
  ((6 : ℝ) * (-u) * (-v) * u) * ((-v) + u + v)^n +
  ((3 : ℝ) * (-u) * u * u) * ((-v) + v + v)^n +
  ((1 : ℝ) * v * v * v) * ((-u) + (-u) + (-u))^n +
  ((3 : ℝ) * v * v * (-v)) * ((-u) + (-u) + u)^n +
  ((3 : ℝ) * v * v * u) * ((-u) + (-u) + v)^n +
  ((3 : ℝ) * v * (-v) * (-v)) * ((-u) + u + u)^n +
  ((6 : ℝ) * v * (-v) * u) * ((-u) + u + v)^n +
  ((3 : ℝ) * v * u * u) * ((-u) + v + v)^n +
  ((1 : ℝ) * (-v) * (-v) * (-v)) * (u + u + u)^n +
  ((3 : ℝ) * (-v) * (-v) * u) * (u + u + v)^n +
  ((3 : ℝ) * (-v) * u * u) * (u + v + v)^n +
  ((1 : ℝ) * u * u * u) * (v + v + v)^n

theorem symmetric_shape_cube_moment (d : SymmetricShape) (z : ℚ)
    (h : d.centered z) (n : ℕ) :
    moment (3 * (z : ℝ)) 1 n (d.poly ^ 3) = formalCubeMoment n (d.u : ℝ) (d.v : ℝ) := by
  rcases h with ⟨h0, h1, h2, h3⟩
  have c0 : (d.lowOuter : ℝ) = (z : ℝ) - (d.v : ℝ) := by exact_mod_cast h0
  have c1 : (d.lowInner : ℝ) = (z : ℝ) - (d.u : ℝ) := by exact_mod_cast h1
  have c2 : (d.highInner : ℝ) = (z : ℝ) + (d.u : ℝ) := by exact_mod_cast h2
  have c3 : (d.highOuter : ℝ) = (z : ℝ) + (d.v : ℝ) := by exact_mod_cast h3
  let u : ℝ := d.u
  let v : ℝ := d.v
  have expand : d.poly ^ 3 =
  C ((1 : ℝ) * (-u) * (-u) * (-u)) * X^(d.lowOuter + d.lowOuter + d.lowOuter) +
  C ((3 : ℝ) * (-u) * (-u) * v) * X^(d.lowOuter + d.lowOuter + d.lowInner) +
  C ((3 : ℝ) * (-u) * (-u) * (-v)) * X^(d.lowOuter + d.lowOuter + d.highInner) +
  C ((3 : ℝ) * (-u) * (-u) * u) * X^(d.lowOuter + d.lowOuter + d.highOuter) +
  C ((3 : ℝ) * (-u) * v * v) * X^(d.lowOuter + d.lowInner + d.lowInner) +
  C ((6 : ℝ) * (-u) * v * (-v)) * X^(d.lowOuter + d.lowInner + d.highInner) +
  C ((6 : ℝ) * (-u) * v * u) * X^(d.lowOuter + d.lowInner + d.highOuter) +
  C ((3 : ℝ) * (-u) * (-v) * (-v)) * X^(d.lowOuter + d.highInner + d.highInner) +
  C ((6 : ℝ) * (-u) * (-v) * u) * X^(d.lowOuter + d.highInner + d.highOuter) +
  C ((3 : ℝ) * (-u) * u * u) * X^(d.lowOuter + d.highOuter + d.highOuter) +
  C ((1 : ℝ) * v * v * v) * X^(d.lowInner + d.lowInner + d.lowInner) +
  C ((3 : ℝ) * v * v * (-v)) * X^(d.lowInner + d.lowInner + d.highInner) +
  C ((3 : ℝ) * v * v * u) * X^(d.lowInner + d.lowInner + d.highOuter) +
  C ((3 : ℝ) * v * (-v) * (-v)) * X^(d.lowInner + d.highInner + d.highInner) +
  C ((6 : ℝ) * v * (-v) * u) * X^(d.lowInner + d.highInner + d.highOuter) +
  C ((3 : ℝ) * v * u * u) * X^(d.lowInner + d.highOuter + d.highOuter) +
  C ((1 : ℝ) * (-v) * (-v) * (-v)) * X^(d.highInner + d.highInner + d.highInner) +
  C ((3 : ℝ) * (-v) * (-v) * u) * X^(d.highInner + d.highInner + d.highOuter) +
  C ((3 : ℝ) * (-v) * u * u) * X^(d.highInner + d.highOuter + d.highOuter) +
  C ((1 : ℝ) * u * u * u) * X^(d.highOuter + d.highOuter + d.highOuter) := by
    simp only [SymmetricShape.poly, pow_add, map_mul, map_neg, map_one, map_ofNat]
    dsimp [u, v]
    ring
  rw [expand]
  simp only [moment_add, moment_term, one_pow, mul_one, Nat.cast_add]
  change _ = formalCubeMoment n u v
  unfold formalCubeMoment
  have e0 : (d.lowOuter : ℝ) + (d.lowOuter : ℝ) + (d.lowOuter : ℝ) - 3*(z : ℝ) = (-v) + (-v) + (-v) := by
    dsimp [u, v]
    linarith only [c0]
  have e1 : (d.lowOuter : ℝ) + (d.lowOuter : ℝ) + (d.lowInner : ℝ) - 3*(z : ℝ) = (-v) + (-v) + (-u) := by
    dsimp [u, v]
    linarith only [c0, c1]
  have e2 : (d.lowOuter : ℝ) + (d.lowOuter : ℝ) + (d.highInner : ℝ) - 3*(z : ℝ) = (-v) + (-v) + u := by
    dsimp [u, v]
    linarith only [c0, c2]
  have e3 : (d.lowOuter : ℝ) + (d.lowOuter : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = (-v) + (-v) + v := by
    dsimp [u, v]
    linarith only [c0, c3]
  have e4 : (d.lowOuter : ℝ) + (d.lowInner : ℝ) + (d.lowInner : ℝ) - 3*(z : ℝ) = (-v) + (-u) + (-u) := by
    dsimp [u, v]
    linarith only [c0, c1]
  have e5 : (d.lowOuter : ℝ) + (d.lowInner : ℝ) + (d.highInner : ℝ) - 3*(z : ℝ) = (-v) + (-u) + u := by
    dsimp [u, v]
    linarith only [c0, c1, c2]
  have e6 : (d.lowOuter : ℝ) + (d.lowInner : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = (-v) + (-u) + v := by
    dsimp [u, v]
    linarith only [c0, c1, c3]
  have e7 : (d.lowOuter : ℝ) + (d.highInner : ℝ) + (d.highInner : ℝ) - 3*(z : ℝ) = (-v) + u + u := by
    dsimp [u, v]
    linarith only [c0, c2]
  have e8 : (d.lowOuter : ℝ) + (d.highInner : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = (-v) + u + v := by
    dsimp [u, v]
    linarith only [c0, c2, c3]
  have e9 : (d.lowOuter : ℝ) + (d.highOuter : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = (-v) + v + v := by
    dsimp [u, v]
    linarith only [c0, c3]
  have e10 : (d.lowInner : ℝ) + (d.lowInner : ℝ) + (d.lowInner : ℝ) - 3*(z : ℝ) = (-u) + (-u) + (-u) := by
    dsimp [u, v]
    linarith only [c1]
  have e11 : (d.lowInner : ℝ) + (d.lowInner : ℝ) + (d.highInner : ℝ) - 3*(z : ℝ) = (-u) + (-u) + u := by
    dsimp [u, v]
    linarith only [c1, c2]
  have e12 : (d.lowInner : ℝ) + (d.lowInner : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = (-u) + (-u) + v := by
    dsimp [u, v]
    linarith only [c1, c3]
  have e13 : (d.lowInner : ℝ) + (d.highInner : ℝ) + (d.highInner : ℝ) - 3*(z : ℝ) = (-u) + u + u := by
    dsimp [u, v]
    linarith only [c1, c2]
  have e14 : (d.lowInner : ℝ) + (d.highInner : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = (-u) + u + v := by
    dsimp [u, v]
    linarith only [c1, c2, c3]
  have e15 : (d.lowInner : ℝ) + (d.highOuter : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = (-u) + v + v := by
    dsimp [u, v]
    linarith only [c1, c3]
  have e16 : (d.highInner : ℝ) + (d.highInner : ℝ) + (d.highInner : ℝ) - 3*(z : ℝ) = u + u + u := by
    dsimp [u, v]
    linarith only [c2]
  have e17 : (d.highInner : ℝ) + (d.highInner : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = u + u + v := by
    dsimp [u, v]
    linarith only [c2, c3]
  have e18 : (d.highInner : ℝ) + (d.highOuter : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = u + v + v := by
    dsimp [u, v]
    linarith only [c2, c3]
  have e19 : (d.highOuter : ℝ) + (d.highOuter : ℝ) + (d.highOuter : ℝ) - 3*(z : ℝ) = v + v + v := by
    dsimp [u, v]
    linarith only [c3]
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]

set_option maxHeartbeats 3000000 in
theorem formal_moment_matches_jet (u v : ℚ) (n : ℕ) (hn : n ≤ 6) :
    formalCubeMoment (2 * n + 9) (u : ℝ) (v : ℝ) =
      (2 * (u : ℝ) * (v : ℝ) * ((v : ℝ)^2 - (u : ℝ)^2))^3 *
        (distinctScaledJet n (u^2 + v^2) (u^2*v^2) : ℝ) := by
  interval_cases n <;> norm_num [formalCubeMoment, distinctScaledJet] <;> push_cast <;> ring

theorem symmetric_shape_odds (d : SymmetricShape) (z : ℚ) (h : d.centered z)
    (n : ℕ) (hn : n ≤ 6) :
    moment (3 * (z : ℝ)) 1 (2 * n + 9) (d.poly ^ 3) =
      (2 * (d.u : ℝ) * (d.v : ℝ) * ((d.v : ℝ)^2 - (d.u : ℝ)^2))^3 *
        (distinctScaledJet n (d.u^2 + d.v^2) (d.u^2*d.v^2) : ℝ) := by
  rw [symmetric_shape_cube_moment d z h, formal_moment_matches_jet _ _ _ hn]

def SymmetricShape.radiusSum (d : SymmetricShape) : ℚ := d.u^2 + d.v^2
def SymmetricShape.radiusProd (d : SymmetricShape) : ℚ := d.u^2 * d.v^2

def SymmetricShape.amplitude (d : SymmetricShape) : ℝ :=
  2 * (d.u : ℝ) * (d.v : ℝ) * ((d.v : ℝ)^2 - (d.u : ℝ)^2)

private theorem sqLt (u v : ℚ) (hu : 0 < u) (huv : u < v) : u^2 < v^2 := by
  have h := mul_pos (sub_pos.mpr huv) (show 0 < v + u by linarith)
  nlinarith only [h]

private theorem sqInj (u v : ℚ) (hu : 0 < u) (hv : 0 < v) (h : u^2 = v^2) : u = v := by
  have hprod : (u - v) * (u + v) = 0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt (add_pos hu hv)))

theorem SymmetricShape.amplitude_ne_zero (d : SymmetricShape)
    (hu : 0 < d.u) (huv : d.u < d.v) : d.amplitude ≠ 0 := by
  have hu' : 0 < (d.u : ℝ) := by exact_mod_cast hu
  have hv' : 0 < (d.v : ℝ) := by exact_mod_cast (lt_trans hu huv)
  have hd : (d.u : ℝ)^2 < (d.v : ℝ)^2 := by exact_mod_cast (sqLt d.u d.v hu huv)
  exact ne_of_gt (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hu') hv') (sub_pos.mpr hd))

private theorem shapeKeyInj (d e : SymmetricShape) (z : ℚ)
    (hd : d.centered z) (he : e.centered z)
    (hd0 : 0 < d.u) (hd1 : d.u < d.v) (he0 : 0 < e.u) (he1 : e.u < e.v)
    (hs : d.radiusSum = e.radiusSum) (hp : d.radiusProd = e.radiusProd) : d = e := by
  have huv := sqLt d.u d.v hd0 hd1
  have hxy := sqLt e.u e.v he0 he1
  unfold SymmetricShape.radiusSum at hs
  unfold SymmetricShape.radiusProd at hp
  have hprod : (d.v^2 - e.u^2) * (d.v^2 - e.v^2) = 0 := by
    linear_combination d.v^2 * hs - hp
  have hv2 : d.v^2 = e.v^2 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exfalso
      have h' := sub_eq_zero.mp h
      linarith only [h', huv, hxy, hs]
    · exact sub_eq_zero.mp h
  have hu2 : d.u^2 = e.u^2 := by linarith only [hs, hv2]
  have hu := sqInj d.u e.u hd0 he0 hu2
  have hv := sqInj d.v e.v (lt_trans hd0 hd1) (lt_trans he0 he1) hv2
  obtain ⟨h0, h1, h2, h3⟩ := hd
  obtain ⟨k0, k1, k2, k3⟩ := he
  have he0' : d.lowOuter = e.lowOuter := by
    exact_mod_cast (show (d.lowOuter : ℚ) = (e.lowOuter : ℚ) by linarith only [h0, k0, hv])
  have he1' : d.lowInner = e.lowInner := by
    exact_mod_cast (show (d.lowInner : ℚ) = (e.lowInner : ℚ) by linarith only [h1, k1, hu])
  have he2' : d.highInner = e.highInner := by
    exact_mod_cast (show (d.highInner : ℚ) = (e.highInner : ℚ) by linarith only [h2, k2, hu])
  have he3' : d.highOuter = e.highOuter := by
    exact_mod_cast (show (d.highOuter : ℚ) = (e.highOuter : ℚ) by linarith only [h3, k3, hv])
  cases d
  cases e
  simp_all

def SymmetricShape.normalizedCube (d : SymmetricShape) : ℝ[X] :=
  C ((d.amplitude^3)⁻¹) * d.poly^3

private noncomputable def shapeCoefficient (z s p : ℚ) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ d : SymmetricShape, d.centered z ∧ 0 < d.u ∧ d.u < d.v ∧
            d.radiusSum = s ∧ d.radiusProd = p
    then (Classical.choose h).normalizedCube.coeff k
    else 0

private theorem shapeCoefficient_spec (d : SymmetricShape) (z : ℚ) (k : ℕ)
    (hc : d.centered z) (hu : 0 < d.u) (huv : d.u < d.v) :
    shapeCoefficient z d.radiusSum d.radiusProd k = d.normalizedCube.coeff k := by
  classical
  unfold shapeCoefficient
  split
  · rename_i h
    obtain ⟨he, he0, he1, heS, heP⟩ := Classical.choose_spec h
    rw [shapeKeyInj _ d z he hc he0 he1 hu huv heS heP]
  · rename_i h
    exact False.elim (h ⟨d, hc, hu, huv, rfl, rfl⟩)

private theorem weighted_coeff (d : SymmetricShape) (a : ℝ) (k : ℕ)
    (hu : 0 < d.u) (huv : d.u < d.v) :
    a*d.amplitude^3 * d.normalizedCube.coeff k = a * (d.poly^3).coeff k := by
  rw [SymmetricShape.normalizedCube, coeff_C_mul]
  calc
    a * d.amplitude^3 * ((d.amplitude^3)⁻¹ * (d.poly^3).coeff k) =
      a * (d.amplitude^3 * (d.amplitude^3)⁻¹) * (d.poly^3).coeff k := by ring
    _ = _ := by
      rw [mul_inv_cancel₀ (pow_ne_zero 3 (d.amplitude_ne_zero hu huv)), mul_one]

private theorem rescale_jet (n : ℕ) (hn : n ≤ 6) (s p T : ℚ) (hT : T ≠ 0) :
    distinctScaledJet n s p = T^n * distinctScaledJet n (s/T) (p/T^2) := by
  interval_cases n <;> norm_num [distinctScaledJet] <;> field_simp [hT] <;> ring

def symmetricSum (x y z : SymmetricShape) (a b c : ℝ) : ℝ[X] :=
  C a * x.poly^3 + C b * y.poly^3 + C c * z.poly^3

private theorem symmetricSum_vanishing_jet (x y z : SymmetricShape) (t : ℚ) (a b c : ℝ)
    (hx : x.centered t) (hy : y.centered t) (hz : z.centered t)
    (n : ℕ) (hn : n ≤ 6) (h : 2*n+9 < (symmetricSum x y z a b c).rootMultiplicity 1) :
    a*x.amplitude^3 * (distinctScaledJet n x.radiusSum x.radiusProd : ℝ) +
    b*y.amplitude^3 * (distinctScaledJet n y.radiusSum y.radiusProd : ℝ) +
    c*z.amplitude^3 * (distinctScaledJet n z.radiusSum z.radiusProd : ℝ) = 0 := by
  have hm := moment_eq_zero_of_lt_rootMultiplicity (3 * (t : ℝ)) 1 _ h
  simp only [symmetricSum, moment_add, moment_C_mul, symmetric_shape_odds x t hx n hn,
    symmetric_shape_odds y t hy n hn, symmetric_shape_odds z t hz n hn] at hm
  dsimp [SymmetricShape.amplitude, SymmetricShape.radiusSum, SymmetricShape.radiusProd]
  linear_combination hm

/-- A common-center anti-reciprocal three-cube combination at the normalized root. -/
theorem rootMultiplicity_le_21_of_centered (x y z : SymmetricShape) (t : ℚ) (a b c : ℝ)
    (hx : x.centered t) (hy : y.centered t) (hz : z.centered t)
    (hx0 : 0 < x.u) (hx1 : x.u < x.v) (hy0 : 0 < y.u) (hy1 : y.u < y.v)
    (hz0 : 0 < z.u) (hz1 : z.u < z.v) (hne : symmetricSum x y z a b c ≠ 0) :
    (symmetricSum x y z a b c).rootMultiplicity 1 ≤ 21 := by
  by_contra! h
  let T := x.radiusSum + y.radiusSum + z.radiusSum
  have hT : T ≠ 0 := by
    have hxpos : 0 < x.radiusSum := by
      unfold SymmetricShape.radiusSum
      positivity
    have hypos : 0 < y.radiusSum := by
      unfold SymmetricShape.radiusSum
      positivity
    have hzpos : 0 < z.radiusSum := by
      unfold SymmetricShape.radiusSum
      positivity
    exact ne_of_gt (add_pos (add_pos hxpos hypos) hzpos)
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  have hnorm : x.radiusSum / T + y.radiusSum / T + z.radiusSum / T = 1 := by
    rw [← add_div, ← add_div]
    exact div_self hT
  have hn (n : ℕ) (hn : n ≤ 6) :
      a*x.amplitude^3 * (distinctScaledJet n (x.radiusSum/T) (x.radiusProd/T^2) : ℝ) +
      b*y.amplitude^3 * (distinctScaledJet n (y.radiusSum/T) (y.radiusProd/T^2) : ℝ) +
      c*z.amplitude^3 * (distinctScaledJet n (z.radiusSum/T) (z.radiusProd/T^2) : ℝ) = 0 := by
    have hm := symmetricSum_vanishing_jet x y z t a b c hx hy hz n hn (by omega)
    rw [rescale_jet n hn x.radiusSum x.radiusProd T hT,
      rescale_jet n hn y.radiusSum y.radiusProd T hT,
      rescale_jet n hn z.radiusSum z.radiusProd T hT] at hm
    push_cast at hm
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero n hT')
    linear_combination hm
  apply hne
  apply Polynomial.ext
  intro k
  have eq := aggregate_normalized_all distinctNormalized
    (x.radiusSum/T) (y.radiusSum/T) (z.radiusSum/T)
    (x.radiusProd/T^2) (y.radiusProd/T^2) (z.radiusProd/T^2)
    (a*x.amplitude^3) (b*y.amplitude^3) (c*z.amplitude^3)
    hnorm hn (fun s p => shapeCoefficient t (s*T) (p*T^2) k)
  simp only [div_mul_cancel₀ _ hT, div_mul_cancel₀ _ (pow_ne_zero 2 hT),
    shapeCoefficient_spec x t k hx hx0 hx1, shapeCoefficient_spec y t k hy hy0 hy1,
    shapeCoefficient_spec z t k hz hz0 hz1, weighted_coeff x a k hx0 hx1,
    weighted_coeff y b k hy0 hy1, weighted_coeff z c k hz0 hz1] at eq
  simpa only [symmetricSum, coeff_add, coeff_C_mul, coeff_zero] using eq

/-- Equal squared-radius sums give the stronger bound 17. -/
theorem rootMultiplicity_le_17_of_centered_sameS (x y z : SymmetricShape) (t : ℚ) (a b c : ℝ)
    (hx : x.centered t) (hy : y.centered t) (hz : z.centered t)
    (hx0 : 0 < x.u) (hx1 : x.u < x.v) (hy0 : 0 < y.u) (hy1 : y.u < y.v)
    (hz0 : 0 < z.u) (hz1 : z.u < z.v)
    (hxy : x.radiusSum = y.radiusSum) (hxz : x.radiusSum = z.radiusSum)
    (hne : symmetricSum x y z a b c ≠ 0) :
    (symmetricSum x y z a b c).rootMultiplicity 1 ≤ 17 := by
  by_contra! h
  have jet (n : ℕ) (hn : n ≤ 4) :
    a*x.amplitude^3 * (distinctScaledJet n x.radiusSum x.radiusProd : ℝ) +
    b*y.amplitude^3 * (distinctScaledJet n x.radiusSum y.radiusProd : ℝ) +
    c*z.amplitude^3 * (distinctScaledJet n x.radiusSum z.radiusProd : ℝ) = 0 := by
    have hm := symmetricSum_vanishing_jet x y z t a b c hx hy hz n (by omega) (by omega)
    simpa only [← hxy, ← hxz] using hm
  apply hne
  apply Polynomial.ext
  intro k
  have eq := sameS_all_jet x.radiusSum x.radiusProd y.radiusProd z.radiusProd
    (a*x.amplitude^3) (b*y.amplitude^3) (c*z.amplitude^3)
    (jet 0 (by decide)) (jet 2 (by decide)) (jet 4 (by decide))
    (fun p => shapeCoefficient t x.radiusSum p k)
  rw [hxy] at hxz
  rw [hxy] at eq
  have hxk := shapeCoefficient_spec x t k hx hx0 hx1
  have hyk := shapeCoefficient_spec y t k hy hy0 hy1
  have hzk := shapeCoefficient_spec z t k hz hz0 hz1
  rw [hxy] at hxk
  rw [← hxz] at hzk
  rw [hxk, hyk, hzk, weighted_coeff x a k hx0 hx1, weighted_coeff y b k hy0 hy1,
    weighted_coeff z c k hz0 hz1] at eq
  simpa only [symmetricSum, coeff_add, coeff_C_mul, coeff_zero] using eq

/-- Moving a positive candidate root to 1 preserves its multiplicity. -/
theorem rootMultiplicity_rescale (P : ℝ[X]) (r : ℝ) (hr : 0 < r) :
    (P.comp (C r * X)).rootMultiplicity 1 = P.rootMultiplicity r := by
  simpa using Polynomial.rootMultiplicity_comp_C_mul_X_add_C P r 0 1
    (isUnit_iff_ne_zero.mpr (ne_of_gt hr))

/-- An integer sparse numerator and its common positive rational denominator. -/
structure WitnessBase where
  terms : List (ℕ × ℤ)
  denominator : ℕ

/-- Integer coefficients of the numerator after shifting the root to zero. -/
def witnessShift (base : WitnessBase) (n : ℕ) : ℤ :=
  (base.terms.map fun (e, a) => a * (Nat.fast_choose e n : ℤ)).sum

theorem witnessShift_eq_choose (base : WitnessBase) (n : ℕ) :
    witnessShift base n = (base.terms.map fun (e, a) => a * (e.choose n : ℤ)).sum := by
  simp only [witnessShift, Nat.fast_choose, ← Nat.choose_eq_descFactorial_div_factorial]

/-- Finite convolution for the integer numerator of the cube at the shifted root. -/
def witnessCube (base : WitnessBase) (n : ℕ) : ℤ :=
  let shifted := (List.range (n + 1)).map (witnessShift base)
  ((List.range (n + 1)).map fun i =>
    ((List.range (n - i + 1)).map fun j =>
      shifted.getD i 0 * shifted.getD j 0 * shifted.getD (n - i - j) 0).sum).sum

/-- The rational jet of the sum of three weighted shifted cubes. -/
def witnessJet (p q r : WitnessBase) (a b c : ℚ) (n : ℕ) : ℚ :=
  a * (witnessCube p n : ℚ) / (p.denominator : ℚ) ^ 3 +
  b * (witnessCube q n : ℚ) / (q.denominator : ℚ) ^ 3 +
  c * (witnessCube r n : ℚ) / (r.denominator : ℚ) ^ 3

def publicWitnessP : WitnessBase := ⟨[(3, -10), (8, 15), (28, -15), (33, 10)], 1⟩
def publicWitnessQ : WitnessBase := ⟨[(1, -6), (12, 17), (24, -17), (35, 6)], 1⟩
def publicWitnessR : WitnessBase := ⟨[(0, -1), (17, 18), (19, -18), (36, 1)], 1⟩

def publicWitnessJet : ℕ → ℚ :=
  witnessJet publicWitnessP publicWitnessQ publicWitnessR
    (-446497421087421) 376776123046875 (-17971276855468750)

/-- The normalized four-term basis of common center 33 and radii `u,v`. -/
def centeredWitnessBase (u v : ℕ) : WitnessBase :=
  ⟨[(33 + v, 3 * (u : ℤ)), (33 - v, -3 * (u : ℤ)),
    (33 + u, -3 * (v : ℤ)), (33 - u, 3 * (v : ℤ))], u * v * (v ^ 2 - u ^ 2)⟩

def centeredWitnessJet (a : ℚ) : ℕ → ℚ :=
  witnessJet (centeredWitnessBase 4 33) (centeredWitnessBase 9 32)
    (centeredWitnessBase 12 31) a 24 (-13)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem publicWitnessFirst :
    (∀ n : Fin 17, publicWitnessJet n = 0) ∧
      publicWitnessJet 17 = -137507252650516686093750000000 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem centeredWitnessFirst :
    (∀ n : Fin 17, centeredWitnessJet (-11) n = 0) ∧
      centeredWitnessJet (-11) 17 = -409968 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem changedWeightControlFirst :
    (∀ n : Fin 9, centeredWitnessJet (-10) n = 0) ∧
      centeredWitnessJet (-10) 9 = 1 := by
  decide +kernel

end
end SparseCubeRD

theorem PEqualNP.Outside.SparseCubeAux :
    (∀ (x y z : SparseCubeRD.SymmetricShape) (t : ℚ) (a b c : ℝ),
      x.centered t → y.centered t → z.centered t →
      0 < x.u → x.u < x.v → 0 < y.u → y.u < y.v → 0 < z.u → z.u < z.v →
      SparseCubeRD.symmetricSum x y z a b c ≠ 0 →
      (SparseCubeRD.symmetricSum x y z a b c).rootMultiplicity 1 ≤ 21) ∧
    (∀ (x y z : SparseCubeRD.SymmetricShape) (t : ℚ) (a b c : ℝ),
      x.centered t → y.centered t → z.centered t →
      0 < x.u → x.u < x.v → 0 < y.u → y.u < y.v → 0 < z.u → z.u < z.v →
      x.radiusSum = y.radiusSum → x.radiusSum = z.radiusSum →
      SparseCubeRD.symmetricSum x y z a b c ≠ 0 →
      (SparseCubeRD.symmetricSum x y z a b c).rootMultiplicity 1 ≤ 17) ∧
    ((∀ n : Fin 17, SparseCubeRD.publicWitnessJet n = 0) ∧
      SparseCubeRD.publicWitnessJet 17 = -137507252650516686093750000000) ∧
    ((∀ n : Fin 17, SparseCubeRD.centeredWitnessJet (-11) n = 0) ∧
      SparseCubeRD.centeredWitnessJet (-11) 17 = -409968) ∧
    ((∀ n : Fin 9, SparseCubeRD.centeredWitnessJet (-10) n = 0) ∧
      SparseCubeRD.centeredWitnessJet (-10) 9 = 1) :=
  ⟨SparseCubeRD.rootMultiplicity_le_21_of_centered,
    SparseCubeRD.rootMultiplicity_le_17_of_centered_sameS,
    SparseCubeRD.publicWitnessFirst,
    SparseCubeRD.centeredWitnessFirst,
    SparseCubeRD.changedWeightControlFirst⟩
