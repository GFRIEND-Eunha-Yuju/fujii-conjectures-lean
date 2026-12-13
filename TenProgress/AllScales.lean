import TenProgress.Oscillation
import TenProgress.Window
import Fujii.EffectiveContour
import Fujii.EffectiveCriticalBound
import Fujii.ExponentialSlice
import Fujii.FractionalLaplaceCorollary

/-! # All positive scales for the exponential weight at ten
A scaled prime-count lower bound suffices because the spectral amplitude here has
strict slack. This is not an argument at the critical exponent. -/
noncomputable section
open Real Filter
namespace Fujii.TenProgress
open EffectiveAssembly CubeBounds LargeScaleArithmetic

private lemma remainder_change {X : ℝ} (hX : 0 < X) :
    (log X)^2 / sqrt X * (2 * X^(1/3 : ℝ) / 45 - 2) + 100 * log X / X = remainder (log X) := by
  have hcube : X^(1/3 : ℝ) / sqrt X = exp (-log X / 6) := by
    rw [sqrt_eq_rpow, ← rpow_sub hX, rpow_def_of_pos hX]; congr 1; ring
  have hhalf : (sqrt X)⁻¹ = exp (-log X / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hX, ← exp_neg]; congr 1; ring
  have hfull : X⁻¹ = exp (-log X) := by rw [exp_neg, exp_log hX]
  rw [remainder, ← hcube, ← hhalf, ← hfull]; ring

/-- Quantitative sign at ten with an unconditional ordinary-prime count. -/
theorem ten_large (hRH : RH4) {X : ℝ} (hX : (10:ℝ)^6 ≤ X) :
    expRace 10 X < -0.5 * sqrt X / (log X)^2 := by
  let y := log X
  let s := sqrt X
  let m := squareMean 10
  let v := max (EffectiveAssembly.oscillation 10 y) 0
  have h1 : 1 < X := (by norm_num : (1:ℝ)<10^6).trans_le hX
  have hx := zero_lt_one.trans h1
  have hy : 0 < y := log_pos h1
  have hs : 0 < s := sqrt_pos_of_pos hx
  have hm : 0.9715 < m := squareMean_gt_09715 le_rfl
  have hv : v ≤ 0.75*m := oscillation_ten_le hRH y
  have hM := EffectiveMangoldt.mangoldtUpperAt_of_shift hRH (a:=10) le_rfl (by norm_num) h1
    (EffectiveMangoldt.effectiveContour_shift hRH le_rfl (by norm_num) hy.le)
  have hS := reduced_squares (a:=10) le_rfl hX
  change (∑' n : ℕ, mangoldtTerm 10 X n) ≤ s/y * (v+0.44/y) + 100/(s*y) at hM
  change 0.84*(s/y^2)*((y+2)*m-0.003) - 1/2 ≤ oddPrimeSquares 10 X/2 at hS
  have hprime : expRace 10 X ≤ s/y*(v+0.44/y)+100/(s*y) - 0.84*(s/y^2)*((y+2)*m-0.003) +
      (2*X^(1/3:ℝ)/45-2) := by
    linarith only [expRace_lt_mangoldt_sub_squares (a:=10) le_rfl hX, hM, hS, cube_offset_rounding]
  have herr : y^2/s * (100/(s*y)) = 100*y/X := calc
    _ = 100*y/s^2 := by field_simp [hy.ne',hs.ne']
    _ = _ := by rw [show s^2 = X from sq_sqrt hx.le]
  have hnorm : y^2/s * expRace 10 X < -0.5 := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hprime (div_nonneg (sq_nonneg _) hs.le)
    _ = y*(v-0.84*m) + 0.44 + 0.84*(-2*m+0.003) +
        (y^2/s*(2*X^(1/3:ℝ)/45-2)+100*y/X) := by
      rw [← herr]; field_simp [hy.ne',hs.ne']; ring
    _ < _ := by
      rw [remainder_change hx]
      have hnon := mul_nonpos_of_nonneg_of_nonpos hy.le (show v-0.84*m ≤ 0 by linarith only [hv,hm])
      have hrem := remainder_lt_0683 (log_le_log (by norm_num) hX)
      linarith only [hnon,hm,hrem]
  change expRace 10 X < -0.5*s / y^2
  apply (lt_div_iff₀ (sq_pos_of_pos hy)).2
  have ht := (div_lt_iff₀ hs).mp (show y^2*expRace 10 X/s < -0.5 by rwa [div_mul_eq_mul_div] at hnorm)
  linarith only [ht]

/-- The strict sign at all positive scales, not just at or after the explicit cutoff. -/
theorem ten_neg (hRH : RH4) : ∀ X > 0, expRace 10 X < 0 := by
  intro X hX
  rcases le_or_gt X ((10:ℝ)^6) with h | h
  · exact expRace_finite_scales le_rfl (by norm_num) hX (by norm_num at h; exact h)
  · have h1 := (by norm_num : (1:ℝ) < 10^6).trans h
    exact (ten_large hRH h.le).trans (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (sqrt_pos_of_pos hX)) (sq_pos_of_pos (log_pos h1)))

/-- The missing all-scale input on the classical slice. -/
theorem one_neg (hRH : RH4) : ∀ X > 0, expRace 1 X < 0 :=
  expRace_neg_of_sharpness_le one_pos (by norm_num : (1:ℝ) ≤ 10) (ten_neg hRH)

/-- Theorem 2.3: every integer order, with the order-one exclusion in the equivalence. -/
theorem theorem_two_three (hRH : RH4) {k : ℕ} (hk : 1 ≤ k) :
    (∀ X > 0, race (integerKernel k) X < 0) ∧ Tendsto (race (integerKernel k)) atTop atBot ∧
    (CompletelyMonotone (integerObservable k) ↔ 2 ≤ k) :=
  theorem_two_three_of_expRace_neg hRH (one_neg hRH) hk

/-- All sharpnesses admit an order, independently of the critical-exponent endpoint. -/
theorem admissible_nonempty (hRH : RH4) {a : ℝ} (ha : 0 < a) : (admissibleOrders a).Nonempty :=
  ⟨max 1 a, (one_pos.trans_le (le_max_left ..)), fun X hX ↦
    (fractionalRace_neg_of_expRace_one_neg (one_neg hRH) ha le_rfl X hX).le⟩

/-- Last (unnumbered) corollary of §3, with the boundary included. -/
theorem section_three_corollary (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) ↔ 1 + allScaleOrder a ≤ r :=
  fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_nonempty hRH ha hr (admissible_nonempty hRH ha)

end Fujii.TenProgress
