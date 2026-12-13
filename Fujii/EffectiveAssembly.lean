import Fujii.CubeBounds
import Fujii.FiniteScales
import Fujii.ZeroResidues
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! # Effective assembly of Lemma 2.1 in Neroli, *On the Fujii conjectures*

The two pointwise estimates on p. 7 are `MangoldtUpperAt` and `SquareLowerAt`.
The critical condition concerns the real oscillation of §2.1, indexed by zeros of
`chi4.LFunction` and weighted by their analytic multiplicities. `lemma_two_one_of_inputs`
combines those three inputs with the verified finite scales. The proof of the first input
uses the effective explicit formula in the paper. The proof of the second uses the
ordinary prime counting bound of Dusart, Theorem 6.9, for real arguments at least 599.
-/

noncomputable section
open Real Set
namespace Fujii.EffectiveAssembly
open CubeBounds LargeScaleArithmetic

/-- The square mean on p. 7, in the form given by the moment of the exponential law. -/
def squareMean (a : ℝ) : ℝ := Gamma (1 + 1 / (2 * a))

/-- The same bias in the original normalization of §2.1. -/
theorem squareMean_eq_gamma_div {a : ℝ} (ha : 0 < a) :
    squareMean a = Gamma (1 / (2 * a)) / (2 * a) := by
  have hs : 0 < 1 / (2 * a) := by positivity
  rw [squareMean, add_comm, Gamma_add_one hs.ne']
  ring

/-- The supporting tangent to `log ∘ Gamma` at 1 gives the lower bound on the square mean. -/
theorem exp_le_squareMean {a : ℝ} (ha : 0 < a) :
    exp (-eulerMascheroniConstant / (2 * a)) ≤ squareMean a := by
  let t := 1 / (2 * a)
  have ht : 0 < t := by dsimp [t]; positivity
  have hx : 0 < 1 + t := by linarith
  have hd : HasDerivAt (log ∘ Gamma) (-eulerMascheroniConstant) 1 := by
    simpa [Function.comp_def, Gamma_one] using
      Real.hasDerivAt_Gamma_one.log (by simp : Gamma 1 ≠ 0)
  have h := convexOn_log_Gamma.le_slope_of_hasDerivAt (x := 1) (y := 1+t) (show (0 : ℝ) < 1 by norm_num)
    hx (by linarith : 1 < 1 + t) hd
  simp only [slope_def_field, Function.comp_apply, Gamma_one, log_one, sub_zero,
    add_sub_cancel_left] at h
  have hlog := (le_div_iff₀ ht).mp h
  calc
    exp (-eulerMascheroniConstant / (2 * a)) = exp (-eulerMascheroniConstant * t) := by
      congr 1; dsimp [t]; ring
    _ ≤ exp (log (Gamma (1 + t))) := exp_le_exp.mpr hlog
    _ = squareMean a := exp_log (Gamma_pos_of_pos hx)

/-- Uniform numerical bias used in the p. 7 square constant. -/
theorem squareMean_gt_09715 {a : ℝ} (ha : 10 ≤ a) : 0.9715 < squareMean a :=
  (square_mean_exp_gt ha).trans_le (exp_le_squareMean (by linarith))

/-- The real part of the signed zero series of §2.1. Both conjugate zeros are counted.
Each distinct zero carries its vanishing order. -/
def oscillation (a y : ℝ) : ℝ :=
  -(∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * (Complex.Gamma (ρ.val / (a : ℂ)) / (a : ℂ)) *
      Complex.exp (Complex.I * (ρ.val.im : ℂ) * (y : ℂ))).re

/-- The upper bound on the smoothed, log-divided von Mangoldt sum on p. 7.
The integer summand vanishes at 0 and 1. -/
def MangoldtUpperAt (a X : ℝ) : Prop :=
  (∑' n : ℕ, mangoldtTerm a X n) ≤
    sqrt X / log X * (max (oscillation a (log X)) 0 + 0.44 / log X) + 100 / (sqrt X * log X)

/-- The lower bound on half the sum of the odd prime squares on p. 7. -/
def SquareLowerAt (a X : ℝ) : Prop :=
  sqrt X / (log X)^2 * ((log X + 2) * squareMean a - 0.003) - 1/2 ≤ oddPrimeSquares a X / 2

private theorem scaled_remainder_eq {X : ℝ} (hX : 0 < X) :
    (log X)^2 / sqrt X * (2 * X^(1/3 : ℝ) / 45 - 2) + 100 * log X / X = remainder (log X) := by
  have hcube : X^(1/3 : ℝ) / sqrt X = exp (-log X / 6) := by
    rw [sqrt_eq_rpow, ← rpow_sub hX, rpow_def_of_pos hX]
    congr 1; ring
  have hhalf : (sqrt X)⁻¹ = exp (-log X / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hX, ← exp_neg]
    congr 1; ring
  have hfull : X⁻¹ = exp (-log X) := by rw [exp_neg, exp_log hX]
  rw [remainder, ← hcube, ← hhalf, ← hfull]
  ring

/-- Derive the normalized p. 7 display from the two estimates before taking the supremum. -/
theorem scaled_display_of_bounds {a X : ℝ} (ha : 10 ≤ a) (hX : (10 : ℝ)^6 ≤ X)
    (hM : MangoldtUpperAt a X) (hS : SquareLowerAt a X) :
    (log X)^2 / sqrt X * expRace a X ≤
      log X * (max (oscillation a (log X)) 0 - squareMean a) + 0.44 - 1.940 + remainder (log X) := by
  let y := log X
  let s := sqrt X
  let v := max (oscillation a y) 0
  let m := squareMean a
  have hpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hy : 0 < y := log_pos (lt_of_lt_of_le (by norm_num) hX)
  have hs : 0 < s := sqrt_pos_of_pos hpos
  change (∑' n : ℕ, mangoldtTerm a X n) ≤ s/y * (v + 0.44/y) + 100/(s*y) at hM
  change s/y^2 * ((y+2)*m - 0.003) - 1/2 ≤ oddPrimeSquares a X / 2 at hS
  have hprime : expRace a X ≤ s/y * (v + 0.44/y) + 100/(s*y) - s/y^2 * ((y+2)*m - 0.003) +
      (2 * X^(1/3 : ℝ) / 45 - 2) := by
    linarith only [expRace_lt_mangoldt_sub_squares ha hX, hM, hS, cube_offset_rounding]
  have herr : y^2/s * (100/(s*y)) = 100*y/X := calc
    _ = 100*y/s^2 := by field_simp [hy.ne', hs.ne']
    _ = _ := by rw [show s^2 = X from sq_sqrt hpos.le]
  calc
    y^2/s * expRace a X ≤ _ := mul_le_mul_of_nonneg_left hprime (div_nonneg (sq_nonneg y) hs.le)
    _ = y*(v-m) + 0.44 + (-2*m + 0.003) + (y^2/s * (2 * X^(1/3 : ℝ)/45 - 2) + 100*y/X) := by
      rw [← herr]
      field_simp [hy.ne', hs.ne']
      ring
    _ ≤ y*(v-m) + 0.44 - 1.940 + remainder y := by
      rw [scaled_remainder_eq hpos]
      linarith only [square_constant_rounding (squareMean_gt_09715 ha)]

/-- The source margin, including `X = 10^6`. Only the critical condition refers to other scales. -/
theorem expRace_large_of_inputs {a X : ℝ} (ha : 10 ≤ a) (hX : (10 : ℝ)^6 ≤ X)
    (hM : MangoldtUpperAt a X) (hS : SquareLowerAt a X)
    (hcrit : IsLUB (range (oscillation a)) (squareMean a)) :
    expRace a X < -0.8 * sqrt X / (log X)^2 := by
  apply expRace_lt_of_large_display hX _ hcrit (scaled_display_of_bounds ha hX hM hS)
  exact (by norm_num : (0 : ℝ) ≤ 0.9715).trans (squareMean_gt_09715 ha).le

/-- Both conclusions of Lemma 2.1. The two effective displays are needed only on `[10^6,∞)`.
The finite-scale theorem covers all `0 < X ≤ 10^6` throughout the prescribed exponent range. -/
theorem lemma_two_one_of_inputs {a : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hM : ∀ X : ℝ, (10 : ℝ)^6 ≤ X → MangoldtUpperAt a X)
    (hS : ∀ X : ℝ, (10 : ℝ)^6 ≤ X → SquareLowerAt a X)
    (hcrit : IsLUB (range (oscillation a)) (squareMean a)) :
    (∀ X : ℝ, 0 < X → expRace a X < 0) ∧
    (∀ X : ℝ, (10 : ℝ)^6 ≤ X → expRace a X < -0.8 * sqrt X / (log X)^2) := by
  have hlarge (X : ℝ) (hX : (10 : ℝ)^6 ≤ X) := expRace_large_of_inputs ha hX (hM X hX) (hS X hX) hcrit
  refine ⟨?_, hlarge⟩
  intro X hX
  rcases le_or_gt X ((10 : ℝ)^6) with hfin | hbig
  · exact expRace_finite_scales ha ha' hX (by norm_num at hfin ⊢; exact hfin)
  · have hy := log_pos (lt_trans (by norm_num : (1 : ℝ) < 10^6) hbig)
    exact (hlarge X hbig.le).trans (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (sqrt_pos_of_pos hX)) (sq_pos_of_pos hy))

end Fujii.EffectiveAssembly
