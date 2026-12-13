import Fujii.SharpnessTenEuler
import Fujii.BetaZeroMassBound
import Fujii.PeakComparison

/-! # The exponential-slice Gamma tail above height 1127

The Euler recurrence in `SharpnessTenEuler` applies to every positive real part.
We retain 257 factors. Factors 0 and 1 give an inverse-square weight, and the
remaining 255 give a rational lower bound on the squared product. The bound is
uniform for `0 < a ≤ 20.405`. Summing over both signs of the ordinate uses the
project's estimate for the actual beta zeros, counted with multiplicity. -/

noncomputable section
open Set Finset
namespace Fujii.SharpnessFine

/-- The window used for every finite numerical comparison. -/
def window : Finset StripZero := stripZerosIn (-1127) 1127

private def factor (a t : ℝ) (j : ℕ) : ℝ := 1 + (t / (1/2 + (j:ℝ)*a))^2

private lemma euler_product {a : ℝ} (ha : 0 < a) (t : ℝ) (n : ℕ) :
    (gammaRatio a (1/2) t)^2 * ∏ j ∈ Finset.range n, factor a t j ≤ 1 := by
  let z : ℂ := vertical (1/2) t / a
  have hre : z.re = (1/2 : ℝ)/a := by simp [z]
  have him : z.im = t/a := by simp [z]
  have hf (j : ℕ) : 1 + (z.im / (z.re + j))^2 = factor a t j := by
    rw [hre, him, factor]
    have hden : 0 < (1/2 : ℝ)/a + j := by positivity
    have hden' : 0 < 1/2 + (j:ℝ)*a := by positivity
    congr 2
    field_simp
  have he := gamma_ratio_sq_mul_euler_factors_le_one (z := z) (by rw [hre]; positivity) n
  simp_rw [hf] at he
  simpa only [hre, gammaRatio] using he

set_option maxRecDepth 10000 in
private lemma rational_product : (10:ℝ)^64 ≤ ∏ j ∈ Finset.range 255,
    (1 + (1127 / (1/2 + ((j:ℝ)+2) * (20405/1000)))^2) := by
  let q : ℚ := ∏ j ∈ Finset.range 255, (1 + (1127 / (1/2 + ((j:ℚ)+2) * (20405/1000)))^2)
  have h : (10:ℚ)^64 ≤ q := by decide +kernel
  have hc : (((10:ℚ)^64 : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
  dsimp only [q] at hc
  push_cast at hc
  exact hc

/-- Pointwise normalized Gamma tail with the same inverse-square weight as `betaZeroMass`. -/
theorem gammaRatio_tail {a t : ℝ} (ha : 0 < a) (hu : a ≤ 20.405) (ht : 1127 ≤ |t|) :
    gammaRatio a (1/2) t ≤ (11 / 10^32) / (1/4 + t^2) := by
  let D : ℝ := 1/4 + t^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hprod : (10:ℝ)^64 ≤ ∏ j ∈ Finset.range 255, factor a t (j+2) := by
    apply rational_product.trans (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_)
    intro j _
    let k : ℝ := (j:ℝ) + 2
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hb : 0 < 1/2 + k*a := by positivity
    have hden : 1/2 + k*a ≤ 1/2 + k*(20405/1000) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by convert hu using 1; norm_num) hk)
    have hfrac : 1127 / (1/2 + k*(20405/1000)) ≤ |t| / (1/2 + k*a) :=
      (div_le_div_of_nonneg_left (by norm_num) hb hden).trans (div_le_div_of_nonneg_right ht hb.le)
    have hsq := pow_le_pow_left₀ (by dsimp [k]; positivity) hfrac 2
    simp only [factor, Nat.cast_add, Nat.cast_ofNat, div_pow, sq_abs, k] at hsq ⊢
    exact add_le_add le_rfl hsq
  let b : ℝ := 1/2+a
  have hb : 0 < b := by dsimp [b]; positivity
  have hb22 : b ≤ 22 := by dsimp [b]; linarith
  have hb2 : (1/2:ℝ)^2 ≤ b^2 := pow_le_pow_left₀ (by norm_num) (by dsimp [b]; linarith) 2
  have hf1 : D/22^2 ≤ factor a t 1 := calc
    D/22^2 ≤ D/b^2 := div_le_div_of_nonneg_left hD.le (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hb22 2)
    _ ≤ (b^2+t^2)/b^2 := div_le_div_of_nonneg_right (by dsimp [D]; linarith) (sq_nonneg _)
    _ = factor a t 1 := by simp only [factor, Nat.cast_one, one_mul, ← show 1/2+a=b from rfl, div_pow]; field_simp
  have hf0 : factor a t 0 = 4*D := by norm_num [factor, D]; ring
  have hsplit : (∏ j ∈ Finset.range 257, factor a t j) =
      (∏ j ∈ Finset.range 255, factor a t (j+2)) * factor a t 1 * factor a t 0 := by
    rw [show 257 = 256+1 by decide, Finset.prod_range_succ', show 256 = 255+1 by decide, Finset.prod_range_succ']
  have hp : (10:ℝ)^64 * (D/22^2) * (4*D) ≤ ∏ j ∈ Finset.range 257, factor a t j := by
    rw [hsplit, hf0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hprod hf1 (by positivity) ((by norm_num : 0 ≤ (10:ℝ)^64).trans hprod)) (by positivity)
  have he := (mul_le_mul_of_nonneg_left hp (sq_nonneg (gammaRatio a (1/2) t))).trans (euler_product ha t 257)
  have hsq : (gammaRatio a (1/2) t * D * 10^32)^2 ≤ (11:ℝ)^2 := by nlinarith only [he]
  have hlin := (sq_le_sq₀ (by positivity [gammaRatio_pos ha (by norm_num : (0:ℝ)<1/2) t]) (by norm_num)).mp hsq
  exact (le_div_iff₀ hD).mpr ((le_div_iff₀ (by norm_num : (0:ℝ) < 10^32)).mpr hlin)

/-- The order-one coefficient in the common-phase certificate, per zero of either sign. -/
theorem coefficient_one_eq_gamma {a : ℝ} (ha : 0 < a) (z : StripZero) :
    normalizedPhaseCoefficients a 1 z =
      (-2 : ℂ) * (zeroMultiplicity z : ℂ) * Complex.Gamma (vertical (1/2) z.val.im / a) /
        (Real.Gamma ((1/2)/a) : ℂ) := by
  have hcenter := mellinSymbol_real ha (by norm_num : (0:ℝ) < 1/2) 1
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Real.rpow_one] at hcenter
  rw [normalizedPhaseCoefficients, hcenter, mellinSymbol_one ha (by simp [vertical_re])]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

private lemma norm_coefficient {a : ℝ} (ha : 0 < a) (z : StripZero) :
    ‖normalizedPhaseCoefficients a 1 z‖ = 2 * (zeroMultiplicity z : ℝ) * gammaRatio a (1/2) z.val.im := by
  rw [coefficient_one_eq_gamma ha]
  have hΓ : 0 < Real.Gamma ((1/2)/a) := Real.Gamma_pos_of_pos (by positivity)
  simp only [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hΓ, gammaRatio]
  ring

/-- All omitted normalized coefficients together contribute less than `4 / 10^32`
    in absolute value, even when the finite phases are chosen jointly. -/
theorem tail_lt (hRH : RH4) {a : ℝ} (ha : 0 < a) (hu : a ≤ 20.405) :
    (∑' z : ↑((window : Set StripZero)ᶜ), ‖normalizedPhaseCoefficients a 1 z.val‖) < 4 / 10^32 := by
  let W : Set StripZero := (window : Set StripZero)ᶜ
  let mass (z : StripZero) : ℝ := (zeroMultiplicity z : ℝ)/(1/4+z.val.im^2)
  have hm : Summable mass := (betaZeroMass_hasSum_completed hRH).summable
  have hr : Summable (fun z : W ↦ ‖normalizedPhaseCoefficients a 1 z.val‖) :=
    (normalizedPhaseCoefficients_summable hRH ha one_pos).subtype _
  have hpoint (z : W) : ‖normalizedPhaseCoefficients a 1 z.val‖ ≤ (22/10^32)*mass z.val := by
    have hout : z.val ∉ stripZerosIn (-1127) 1127 := z.property
    have ht : (1127:ℝ) ≤ |z.val.val.im| := by
      contrapose! hout
      exact mem_stripZerosIn.mpr ⟨(abs_lt.mp hout).1.le, (abs_lt.mp hout).2.le⟩
    rw [norm_coefficient ha]
    calc _ ≤ 2*(zeroMultiplicity z.val : ℝ)*((11/10^32)/(1/4+z.val.val.im^2)) :=
            mul_le_mul_of_nonneg_left (gammaRatio_tail ha hu ht) (by positivity)
         _ = _ := by dsimp only [mass]; ring
  have hmass : (∑' z : W, mass z.val) ≤ betaZeroMass :=
    Summable.tsum_subtype_le mass W (fun _ ↦ by dsimp only [mass]; positivity) hm
  calc _ ≤ ∑' z : W, (22/10^32)*mass z.val := hr.tsum_le_tsum hpoint ((hm.subtype _).mul_left _)
       _ = (22/10^32) * ∑' z : W, mass z.val := tsum_mul_left ..
       _ ≤ (22/10^32) * betaZeroMass := mul_le_mul_of_nonneg_left hmass (by norm_num)
       _ < (22/10^32) * (1/6) := mul_lt_mul_of_pos_left (betaZeroMass_lt_one_sixth hRH) (by norm_num)
       _ < 4/10^32 := by norm_num

end Fujii.SharpnessFine
