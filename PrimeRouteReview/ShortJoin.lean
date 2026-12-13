import PrimeRouteReview.ExplicitJoin

/-! # Joining two explicit estimates at `2^33`
The finite prime-count anchor is `2097751`. The middle band uses a finite
square-root estimate for `ψ`; the tail uses a logarithmic estimate for `θ`.
-/

noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set EffectiveSquares DusartBound

/-- The crossing point is in both the finite and the logarithmic estimate ranges. -/
theorem overlap_at_two_pow_33 : exp 22 ≤ (2 : ℝ)^33 ∧ (2 : ℝ)^33 ≤ 10^10 := by
  have h : 22 ≤ log ((2 : ℝ)^33) := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_gt_d9]
  exact ⟨(exp_le_exp.mpr h).trans_eq (exp_log (by norm_num)), by norm_num⟩

/-- In the middle band, the `ψ` error is at most `0.45 t/(log t)^2`. -/
theorem scaled_mid {t : ℝ} (ht : t ∈ Icc (2097751 : ℝ) (2^33)) :
    (4/5 : ℝ)*sqrt t ≤ (45/100)*(t/(log t)^2) := by
  have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hl := log_pos ht1
  have hL : log t ≤ 24 := by
    have h := log_le_log (by positivity : 0 < t) ht.2
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, log_two_lt_d9]
  have hs : 1024 ≤ sqrt t := by
    have ha : (1024 : ℝ)^2 ≤ t := (by norm_num : (1024 : ℝ)^2 ≤ 2097751).trans ht.1
    simpa [sqrt_sq (by norm_num : (0 : ℝ) ≤ 1024)] using sqrt_le_sqrt ha
  have hq : (4/5 : ℝ)*(log t)^2 ≤ (45/100)*sqrt t :=
    calc (4/5 : ℝ)*(log t)^2 ≤ (4/5)*24^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hL 2) (by norm_num)
      _ ≤ (45/100)*sqrt t := by linarith only [hs]
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hl)]
  calc (4/5 : ℝ)*sqrt t*(log t)^2 = sqrt t*((4/5)*(log t)^2) := by ring
    _ ≤ sqrt t*((45/100)*sqrt t) := mul_le_mul_of_nonneg_left hq (sqrt_nonneg _)
    _ = (45/100)*t := by rw [← mul_assoc, mul_comm (sqrt t) (45/100), mul_assoc, mul_self_sqrt (by linarith)]

/-- The middle band has theta error coefficient `0.45 + 0.31`, in the square-log normalization. -/
theorem mixed_of_finite_psi {t : ℝ} (ht : t ∈ Icc (2097751 : ℝ) (2^33))
    (hψ : |Chebyshev.psi t-t| ≤ (4/5)*sqrt t) :
    t-(1-4/5)*(t/log t)-(9/5)*(t/(log t)^2) ≤ Chebyshev.theta t := by
  have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hψ' := (abs_le.mp (hψ.trans (scaled_mid ht))).1
  have hp := psi_sub_theta_031 ((by norm_num : (2097152:ℝ) ≤ 2097751).trans ht.1)
  apply mixed_theta_of_constant (A := 76/100) ht1 (by linarith [(log_pos ht1)])
  linarith only [hψ',hp]

/-- The coefficient `0.0077629` is compared in the logarithmic, not square-log, normalization. -/
theorem mixed_of_theta_log {t : ℝ} (ht : 1 < t)
    (hθ : |Chebyshev.theta t-t| ≤ 0.0077629*t/log t) :
    t-(1-4/5)*(t/log t)-(9/5)*(t/(log t)^2) ≤ Chebyshev.theta t := by
  have ht0 : 0 ≤ t := by linarith
  have hl := log_pos ht
  have h1 : 0.0077629*t/log t ≤ (1-4/5)*(t/log t) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg ht0 hl.le)
  have h2 : 0 ≤ (9/5 : ℝ)*(t/(log t)^2) := by positivity
  linarith only [(abs_le.mp (hθ.trans h1)).1, h2]

/-- The numerical inputs to the join are exactly an interval `ψ` estimate and a `θ` tail. -/
theorem count_of_explicit_psi_and_theta
    (hψ : ∀ t : ℝ, 1500 ≤ t → t ≤ 10^10 → |Chebyshev.psi t-t| ≤ (4/5)*sqrt t)
    (hθ : ∀ t : ℝ, exp 22 ≤ t → |Chebyshev.theta t-t| ≤ 0.0077629*t/log t)
    {x : ℝ} (hx : 599 ≤ x) : x/log x+(4/5)*x/(log x)^2 ≤ primeCount x := by
  refine count_from_mixed_band le_rfl (fun t ht => (ht.1.not_ge ht.2).elim) ?_ hx
  intro t ht
  rcases le_total t ((2:ℝ)^33) with hi | hi
  · exact mixed_of_finite_psi ⟨ht,hi⟩ (hψ t (by linarith) (hi.trans overlap_at_two_pow_33.2))
  · exact mixed_of_theta_log (lt_of_lt_of_le (by norm_num) ht)
      (hθ t (overlap_at_two_pow_33.1.trans hi))

end Fujii.PrimeRouteReview
