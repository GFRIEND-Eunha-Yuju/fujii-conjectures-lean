import Fujii.DusartPrimePowers
import Fujii.DusartRange

/-! # Joining the effective Chebyshev tail to a verified prime count

We transport the Abel boundary term from 131671 using the prime count on the
intervening interval. At `2^21` the one-sided Schoenfeld estimate for `ψ` and
the elementary prime-power correction fit inside the same `9/5` coefficient.
-/

noncomputable section

namespace Fujii.DusartBound

open MeasureTheory Real Set
open Fujii.EffectiveSquares (DusartLower599 dusartMinorant primeCount)
open private coeff thetaPrimitive logTerm_deriv count_div_intervalIntegrable from Fujii.DusartBound
open private scaled_primePower_bound from Fujii.DusartPrimePowers

private def anchorPrimitive (x : ℝ) := x / log x + coeff * (x / (log x)^2)

private lemma anchorPrimitive_eq {x : ℝ} (hx : 1 < x) :
    anchorPrimitive x = thetaPrimitive x * log x := by
  have hl := (log_pos hx).ne'
  unfold anchorPrimitive thetaPrimitive
  field_simp

private lemma anchor_iff_integral {x : ℝ} (hx : 2 ≤ x) :
    thetaPrimitive x ≤ primeCount x - Chebyshev.theta x / log x ↔
      anchorPrimitive x ≤ ∫ t in (2:ℝ)..x, primeCount t / t := by
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hl := log_pos hx1
  have h := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx
  change Chebyshev.theta x = primeCount x * log x - ∫ t in (2:ℝ)..x, primeCount t / t at h
  rw [anchorPrimitive_eq hx1, h, show primeCount x - (primeCount x * log x -
    ∫ t in (2:ℝ)..x, primeCount t / t) / log x = (∫ t in (2:ℝ)..x, primeCount t / t) / log x by
      field_simp; ring, le_div_iff₀ hl]

/-- Extend the certified Abel boundary term to any later point covered by the count. -/
theorem theta_integral_at_of_prefix {B : ℝ} (hB : 131671 ≤ B)
    (hπ : ∀ t : ℝ, 131671 ≤ t → t ≤ B → dusartMinorant t ≤ primeCount t) :
    B / (log B)^2 + (9/5:ℝ) * (B / (log B)^3) ≤ primeCount B - Chebyshev.theta B / log B := by
  change thetaPrimitive B ≤ _
  apply (anchor_iff_integral (by linarith : 2 ≤ B)).2
  have hstart := (anchor_iff_integral (by norm_num : 2 ≤ (131671:ℝ))).1 theta_integral_at_cut
  let g := fun t : ℝ => (1/log t - 1/(log t)^2) + coeff * (1/(log t)^2 - 2/(log t)^3)
  have hd {t : ℝ} (ht : 1 < t) : HasDerivAt anchorPrimitive (g t) t := by
    convert (logTerm_deriv 0 ht).add ((logTerm_deriv 1 ht).const_mul coeff) using 1
    · funext v; simp [anchorPrimitive]
    · dsimp [g]; ring
  have hi : IntervalIntegrable g volume 131671 B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hB]
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
    have ht0 := (zero_lt_one.trans ht1).ne'
    have hl := (log_pos ht1).ne'
    exact (show ContinuousAt g t by dsimp [g]; fun_prop (disch := simp [hl])).continuousWithinAt
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := anchorPrimitive) (f' := g)
    (a := 131671) (b := B) (fun t ht => hd (by rw [uIcc_of_le hB] at ht; linarith [ht.1])) hi
  have hp := count_div_intervalIntegrable (by norm_num : 0 < (131671:ℝ)) hB
  have hcmp := intervalIntegral.integral_mono_on hB hi hp (by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
    have ht0 := zero_lt_one.trans ht1
    have hl := log_pos ht1
    calc g t ≤ 1/log t + 1/(log t)^2 := by
           dsimp [g, coeff]
           field_simp
           nlinarith only [hl]
         _ = dusartMinorant t / t := by unfold dusartMinorant; field_simp
         _ ≤ primeCount t / t := div_le_div_of_nonneg_right (hπ t ht.1 ht.2) ht0.le)
  rw [heval] at hcmp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (count_div_intervalIntegrable (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 131671)) hp
  linarith only [hstart, hcmp, hsplit]

/-- Abel summation at a variable overlap point with the explicit `9/5` tail. -/
theorem dusartLower599_of_overlapping_theta {B : ℝ} (hB : 131671 ≤ B)
    (hπ : ∀ t : ℝ, 599 ≤ t → t ≤ B → dusartMinorant t ≤ primeCount t)
    (hθ : ∀ t : ℝ, B ≤ t → t - (9/5:ℝ) * (t / (log t)^2) ≤ Chebyshev.theta t) :
    DusartLower599 := by
  intro x hx
  rcases le_total x B with hxc | hcx
  · exact hπ x hx hxc
  have hB1 : 1 < B := lt_of_lt_of_le (by norm_num) hB
  let f := fun t : ℝ => Chebyshev.theta t / (t * (log t)^2)
  let g := fun t : ℝ => (1/(log t)^2 - 2/(log t)^3) + coeff * (1/(log t)^3 - 3/(log t)^4)
  have hd {t : ℝ} (ht : 1 < t) : HasDerivAt thetaPrimitive (g t) t := by
    convert (logTerm_deriv 1 ht).add ((logTerm_deriv 2 ht).const_mul coeff) using 1
    · funext v; norm_num [thetaPrimitive]
    · norm_num [g]
  have hi : IntervalIntegrable g volume B x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcx]
    intro t ht
    have ht1 := lt_of_lt_of_le hB1 ht.1
    have ht0 := (zero_lt_one.trans ht1).ne'
    have hl := (log_pos ht1).ne'
    exact (show ContinuousAt g t by dsimp [g]; fun_prop (disch := simp [hl])).continuousWithinAt
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := thetaPrimitive) (f' := g)
    (fun t ht => hd (by rw [uIcc_of_le hcx] at ht; exact lt_of_lt_of_le hB1 ht.1)) hi
  have hi2 {u : ℝ} (hu : 2 ≤ u) : IntervalIntegrable f volume 2 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr (Chebyshev.integrableOn_theta_div_id_mul_log_sq u)
  have h2c : (2:ℝ) ≤ B := by linarith
  have h2x := h2c.trans hcx
  have hif : IntervalIntegrable f volume B x := (hi2 h2x).mono_set (by
    rw [uIcc_of_le hcx, uIcc_of_le h2x]; exact Icc_subset_Icc_left h2c)
  have hcompare := intervalIntegral.integral_mono_on hcx hi hif (by
    intro t ht
    have ht1 := lt_of_lt_of_le hB1 ht.1
    have ht0 := zero_lt_one.trans ht1
    have hl := log_pos ht1
    calc g t ≤ (t - coeff*(t/(log t)^2))/(t*(log t)^2) := by
           apply sub_nonneg.mp
           rw [show (t - coeff*(t/(log t)^2))/(t*(log t)^2) - g t =
             (1/5:ℝ)/(log t)^3 + (18/5:ℝ)/(log t)^4 by dsimp [g, coeff]; field_simp; ring]
           positivity
         _ ≤ f t := div_le_div_of_nonneg_right (hθ t ht.1) (by positivity))
  rw [hg] at hcompare
  have hx1 := lt_of_lt_of_le hB1 hcx
  have hlx := log_pos hx1
  have hxθ := div_le_div_of_nonneg_right (hθ x hcx) hlx.le
  have hxcnt := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2x
  have hccnt := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2c
  change primeCount x = Chebyshev.theta x / log x + ∫ t in 2..x, f t at hxcnt
  change primeCount B = Chebyshev.theta B / log B + ∫ t in 2..B, f t at hccnt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi2 h2c) hif
  have hanchor : thetaPrimitive B ≤ primeCount B - Chebyshev.theta B / log B :=
    theta_integral_at_of_prefix hB (fun t ht htB => hπ t (by linarith) htB)
  calc dusartMinorant x = (x-coeff*(x/(log x)^2))/log x + thetaPrimitive x := by
         unfold dusartMinorant thetaPrimitive; field_simp; ring
       _ ≤ primeCount x := by linarith only [hxθ, hanchor, hcompare, hccnt, hxcnt, hsplit]

/-- The exact Schoenfeld error and the elementary higher prime powers share the Abel budget
starting at `2^21`. This is a pointwise implication at the same argument. -/
theorem theta_lower_of_schoenfeld_at {x : ℝ} (hx : 2097152 ≤ x)
    (hψ : x - Chebyshev.psi x ≤ sqrt x * (log x)^2 / (8 * π)) :
    x - (9/5:ℝ) * (x / (log x)^2) ≤ Chebyshev.theta x := by
  let w := (x / 2097152) ^ ((8:ℝ)⁻¹)
  have hw : 1 ≤ w := one_le_rpow ((le_div_iff₀ (by norm_num)).2 (by linarith)) (by norm_num)
  have hwp : 0 < w := zero_lt_one.trans_le hw
  have hxw : x = 2097152 * w^8 := by
    have h := rpow_inv_natCast_pow (n := 8) (show 0 ≤ x / 2097152 by linarith) (by decide)
    change w^8 = x / 2097152 at h
    rw [h]; ring
  have hL := log_pos (show 1 < x by linarith)
  have hlog : log x ≤ (73/5:ℝ) * w := by
    have hc : log (2097152:ℝ) = 21 * log 2 := by
      rw [show (2097152:ℝ) = 2^21 by norm_num, log_pow]; norm_num
    rw [hxw, log_mul (by norm_num) (pow_ne_zero _ hwp.ne'), hc, log_pow]; norm_num
    linarith only [log_le_sub_one_of_pos hwp, log_two_lt_d9, hw]
  have hsqrt : sqrt x ≤ 1500*w^4 := by
    apply (sqrt_le_left (by positivity)).2
    rw [hxw]
    nlinarith only [pow_nonneg hwp.le 8]
  have hscaled : x = 131072 * (2*w^2)^4 := by rw [hxw]; ring
  have hpow := scaled_primePower_bound (show 131072 ≤ x by linarith)
    (show 1 ≤ 2*w^2 by nlinarith only [(one_le_pow₀ hw : 1 ≤ w^2)]) hscaled
  have hcorr : Chebyshev.psi x - Chebyshev.theta x ≤ 2976*w^4 := by
    convert hpow using 1; ring
  have hlog2 := pow_le_pow_left₀ hL.le hlog 2
  have hden : (24:ℝ) ≤ 8 * π := by linarith only [Real.pi_gt_three]
  have herr : x - Chebyshev.psi x ≤ 1500*w^4*((73/5)*w)^2/24 := calc
    _ ≤ sqrt x * (log x)^2 / (8 * π) := hψ
    _ ≤ sqrt x * (log x)^2 / 24 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ ≤ _ := by gcongr
  have hsum : x - Chebyshev.theta x ≤ 1500*w^4*((73/5)*w)^2/24 + 2976*w^4 := by
    linarith only [herr, hcorr]
  have hbudget : x - Chebyshev.theta x ≤ (9/5:ℝ) * (x / (log x)^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hL)]
    calc _ ≤ (1500*w^4*((73/5)*w)^2/24 + 2976*w^4)*(((73/5)*w)^2) :=
             mul_le_mul hsum hlog2 (sq_nonneg _) (by positivity)
         _ ≤ (9/5:ℝ)*(2097152*w^8) := by
             have := pow_le_pow_right₀ hw (show 6 ≤ 8 by decide)
             nlinarith only [this, pow_nonneg hwp.le 8]
         _ = _ := by rw [hxw]
  linarith only [hbudget]

/-- The Abel boundary value at the common endpoint of the finite and analytic arguments. -/
theorem theta_integral_at_two_pow_21 :
    (2097152:ℝ) / (log 2097152)^2 + (9/5:ℝ) * (2097152 / (log 2097152)^3) ≤
      primeCount 2097152 - Chebyshev.theta 2097152 / log 2097152 :=
  theta_integral_at_of_prefix (by norm_num) (fun _ ht htB =>
    dusartMinorant_le_primeCount_up_to_2097751 (by linarith) (by linarith))

/-- One side of Schoenfeld's estimate on the explicit remaining tail suffices. -/
theorem dusartLower599_of_schoenfeld_tail
    (hψ : ∀ x : ℝ, 2097152 ≤ x → x - Chebyshev.psi x ≤ sqrt x * (log x)^2 / (8 * π)) :
    DusartLower599 :=
  dusartLower599_of_overlapping_theta (B := 2097152) (by norm_num)
    (fun _ ht htB => dusartMinorant_le_primeCount_up_to_2097751 ht (by linarith))
    (fun x hx => theta_lower_of_schoenfeld_at hx (hψ x hx))

end Fujii.DusartBound
