import PrimeRouteReview.Clipped

/-! Retain the third-order term in the already certified Abel boundary value.
The resulting two alternatives use no count certificate beyond 2097751.
The explicit one-sided theta or psi premise in each final implication is NOT discharged here. -/
noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set MeasureTheory EffectiveSquares DusartBound
open private logTerm_deriv from Fujii.DusartBound

/-- A single Abel boundary value, plus a mixed one-sided theta error on a finite interval.
The `d / log³` term at the boundary pays for the additional `d / log²` theta error. -/
theorem weak_count_with_abel_credit {B U c d : ℝ} (hB : 2 ≤ B) (hd : 0 ≤ d) (hdc : d ≤ 1+c)
    (hanchor : B/(log B)^2+d*(B/(log B)^3) ≤ primeCount B-Chebyshev.theta B/log B)
    (hθ : ∀ t ∈ Icc B U, t-(1-c)*(t/log t)-d*(t/(log t)^2) ≤ Chebyshev.theta t)
    {x : ℝ} (hx : x ∈ Icc B U) : x/log x+c*x/(log x)^2 ≤ primeCount x := by
  let f := fun t : ℝ => Chebyshev.theta t/(t*(log t)^2)
  let H := fun t : ℝ => t/(log t)^2 + d*(t/(log t)^3)
  let g := fun t : ℝ => (1/(log t)^2-2/(log t)^3) + d*(1/(log t)^3-3/(log t)^4)
  have hB1 : 1 < B := by linarith
  have hder {t : ℝ} (ht : 1 < t) : HasDerivAt H (g t) t := by
    convert (logTerm_deriv 1 ht).add ((logTerm_deriv 2 ht).const_mul d) using 1
    norm_num [g]
  have hi : IntervalIntegrable g volume B x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]; intro t ht
    have h := (log_pos (hB1.trans_le ht.1)).ne'
    have ht0 := (zero_lt_one.trans (hB1.trans_le ht.1)).ne'
    exact (show ContinuousAt g t by dsimp [g]; fun_prop (disch := simp [h])).continuousWithinAt
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := g) (a := B) (b := x)
    (fun t ht => hder (by rw [uIcc_of_le hx.1] at ht; exact hB1.trans_le ht.1)) hi
  have hif0 {u : ℝ} (hu : 2 ≤ u) : IntervalIntegrable f volume 2 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr (Chebyshev.integrableOn_theta_div_id_mul_log_sq u)
  have hx2 := hB.trans hx.1
  have hif : IntervalIntegrable f volume B x := (hif0 hx2).mono_set (by
    rw [uIcc_of_le hx.1,uIcc_of_le hx2]; exact Icc_subset_Icc_left hB)
  have hcmp := intervalIntegral.integral_mono_on hx.1 hi hif (by
    intro t ht
    have ht1 := hB1.trans_le ht.1
    have ht0 := (zero_lt_one.trans ht1).ne'; have hl := log_pos ht1
    calc g t ≤ (t-(1-c)*(t/log t)-d*(t/(log t)^2))/(t*(log t)^2) := by
           apply sub_nonneg.mp
           rw [show (t-(1-c)*(t/log t)-d*(t/(log t)^2))/(t*(log t)^2)-g t =
             (1+c-d)/(log t)^3 + 2*d/(log t)^4 by dsimp [g]; field_simp; ring]
           exact add_nonneg (div_nonneg (sub_nonneg.mpr hdc) (by positivity)) (by positivity)
         _ ≤ f t := div_le_div_of_nonneg_right (hθ t ⟨ht.1,ht.2.trans hx.2⟩) (by positivity))
  rw [heval] at hcmp
  have hl := log_pos (hB1.trans_le hx.1)
  have hxθ := div_le_div_of_nonneg_right (hθ x hx) hl.le
  have hcx := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hcB := Chebyshev.primeCounting_eq_theta_div_log_add_integral hB
  change primeCount x = Chebyshev.theta x/log x + ∫ t in 2..x, f t at hcx
  change primeCount B = Chebyshev.theta B/log B + ∫ t in 2..B, f t at hcB
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hif0 hB) hif
  change H B ≤ _ at hanchor
  calc x/log x+c*x/(log x)^2 = (x-(1-c)*(x/log x)-d*(x/(log x)^2))/log x+H x := by
         dsimp [H]; field_simp; ring
       _ ≤ primeCount x := by linarith only [hxθ,hanchor,hcmp,hcx,hcB,hsplit]

/-- Convert a uniform second-log-power error constant to the mixed Abel hypothesis at `t`. -/
theorem mixed_theta_of_constant {c d A t : ℝ} (ht : 1 < t) (hb : A ≤ (1-c)*log t+d)
    (he : t-Chebyshev.theta t ≤ A*(t/(log t)^2)) :
    t-(1-c)*(t/log t)-d*(t/(log t)^2) ≤ Chebyshev.theta t := by
  have hl := log_pos ht
  have h0 := zero_lt_one.trans ht
  have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ t/(log t)^2 by positivity)
  rw [show ((1-c)*log t+d)*(t/(log t)^2) = (1-c)*(t/log t)+d*(t/(log t)^2) by field_simp] at h
  linarith only [h,he]

/-- `21/5` for theta and the frozen anchor suffice for `c=5/6`, from the precise frozen endpoint. -/
theorem fiveSixths_of_theta_four_point_two {U : ℝ}
    (hθ : ∀ t ∈ Icc (2097751:ℝ) U, t-Chebyshev.theta t ≤ (21/5)*(t/(log t)^2))
    {x : ℝ} (hx : x ∈ Icc (2097751:ℝ) U) : x/log x+(5/6)*x/(log x)^2 ≤ primeCount x := by
  apply weak_count_with_abel_credit (c := 5/6) (d := 9/5) (by norm_num : 2 ≤ (2097751:ℝ))
    (by norm_num) (by norm_num) (theta_integral_at_of_prefix (by norm_num)
      (fun _ ht hu => dusartMinorant_le_primeCount_up_to_2097751 (by linarith) hu)) _ hx
  intro t ht
  have hlog := log_le_log (by norm_num : (0:ℝ) < 2^21)
    ((by norm_num : (2:ℝ)^21 ≤ 2097751).trans ht.1)
  rw [log_pow] at hlog; norm_num at hlog
  exact mixed_theta_of_constant (by linarith [ht.1]) (by linarith only [hlog,log_two_gt_d9]) (hθ t ht)

/-- No new ordinary prime counts: a one-sided theta error `4.2 t/log² t` on a single closed
bounded interval suffices. The theorem asserts neither a numerical value of U nor the theta input. -/
theorem exists_anchored_theta_obligation : ∃ U : ℝ, 2097751 ≤ U ∧ ∀ (_ : RH4),
    (∀ t ∈ Icc (2097751:ℝ) U, t-Chebyshev.theta t ≤ (21/5)*(t/(log t)^2)) →
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨U,hU,h⟩ := exists_bounded_prime_obligation
  exact ⟨U,hU,fun hRH hθ => h hRH (fun _ ht => fiveSixths_of_theta_four_point_two hθ (Ioo_subset_Icc_self ht))⟩

/-- Alternative single input on the same type of bounded interval, in the psi convention.
`psi-theta ≤ (4/5)t/log² t` is a frozen, unconditional prime-power theorem. -/
theorem exists_anchored_psi_obligation : ∃ U : ℝ, 2097751 ≤ U ∧ ∀ (_ : RH4),
    (∀ t ∈ Icc (2097751:ℝ) U, t-Chebyshev.psi t ≤ (17/5)*(t/(log t)^2)) →
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨U,hU,h⟩ := exists_anchored_theta_obligation
  refine ⟨U,hU,fun hRH hψ => h hRH (fun t ht => ?_)⟩
  have hp := psi_sub_theta_le_four_fifths (show 131072 ≤ t by linarith [ht.1])
  linarith only [hψ t ht,hp]

end Fujii.PrimeRouteReview
