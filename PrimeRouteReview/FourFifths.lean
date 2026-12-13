import PrimeRouteReview.Anchored

/-! Spend the extra scale range proved by `Clipped` on weakening the *remaining* ordinary
prime obligation. No extra ordinary prime counts, ordinary RH, or external table are used.
The middle `π`, `θ`, `ψ` estimates in the final implications are alternatives, not conclusions. -/
noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set Filter EffectiveSquares EffectiveAssembly DusartBound LargeScaleArithmetic
open private rem_le_pos weaken_count from PrimeRouteReview.Budget
open private positivePart coeff_eq sixth_eq from Fujii.LargeScaleArithmetic
open private scaled_primePower_bound from Fujii.DusartPrimePowers

/-- The positive terms alone fit in 0.304 beyond 28.8; the negative cube credit is not needed. -/
theorem remainder_at_28p8 {y : ℝ} (hy : 144/5 ≤ y) : remainder y < 0.304 := by
  apply (rem_le_pos (by norm_num) hy).trans_lt
  rw [show (144/5 : ℝ) = 28.8 by norm_num]
  simp only [positivePart]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq]
  dyadic_interval (native := false) [prec := 50]

/-- The unrounded budget now permits the fixed second coefficient four fifths. -/
theorem margin_fourFifths_of_window (h : RH4) {X : ℝ} (hx : (10:ℝ)^6 ≤ X)
    (hscale : (2:ℝ)^(208/5:ℝ) ≤ X) (hπ : WeakWindow (4/5) X) :
    expRace alphaStar X < -0.8*sqrt X/(log X)^2 := by
  have hy := log_le_log (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) hscale
  rw [log_rpow (by norm_num : (0:ℝ)<2)] at hy
  exact margin_of_budget h hx (by norm_num) (by norm_num)
    (remainder_at_28p8 (by linarith only [hy,log_two_gt_d9])) (by norm_num) hπ

/-- Retain coefficient one on the certified scale band, and on the non-effective PNT tail;
only the bounded open middle interval requires a new prime count bound, with coefficient 4/5. -/
theorem exists_fourFifths_prime_obligation : ∃ U : ℝ, 2097751 ≤ U ∧ ∀ (_ : RH4),
    (∀ t ∈ Ioo (2097751:ℝ) U, t/log t+(4/5)*t/(log t)^2 ≤ primeCount t) →
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 eventually_dusartMinorant_le_primeCount
  refine ⟨max 2097751 b,le_max_left ..,?_⟩
  intro h hπ
  have hall {X : ℝ} (hx : (10:ℝ)^6 ≤ X) : expRace alphaStar X < -0.8*sqrt X/(log X)^2 := by
    rcases le_or_gt X ((2:ℝ)^(208/5:ℝ)) with hs | hs
    · exact margin_two_pow_41p6 h hx hs
    apply margin_fourFifths_of_window h hx hs.le
    intro t hl _
    have ht := (square_cutoff_gt_599 (log_le_log (by norm_num) hx)).le.trans hl
    rcases le_or_gt t (2097751:ℝ) with hf | hf
    · exact weaken_count (by linarith) (by norm_num) (dusartMinorant_le_primeCount_up_to_2097751 ht hf)
    rcases lt_or_ge t (max 2097751 b) with hm | hm
    · exact hπ t ⟨hf,hm⟩
    · exact weaken_count (by linarith) (by norm_num) (hb t ((le_max_right ..).trans hm))
  refine ⟨?_,fun _ hx => hall hx⟩
  intro X hX
  rcases le_or_gt X ((10:ℝ)^6) with hs | hs
  · exact expRace_finite_scales (alphaStar_spec h).1.1.le (alphaStar_spec h).1.2.le hX (by norm_num at hs; exact hs)
  · exact (hall hs.le).trans (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sqrt_pos_of_pos hX))
      (sq_pos_of_pos (log_pos (lt_trans (by norm_num) hs))))

/-- With the frozen d=9/5 boundary exactly d=1+c; this permits the one-sided constant 4.71. -/
theorem fourFifths_of_theta_471 {U : ℝ}
    (hθ : ∀ t ∈ Icc (2097751:ℝ) U, t-Chebyshev.theta t ≤ (471/100)*(t/(log t)^2))
    {x : ℝ} (hx : x ∈ Icc (2097751:ℝ) U) : x/log x+(4/5)*x/(log x)^2 ≤ primeCount x := by
  apply weak_count_with_abel_credit (c := 4/5) (d := 9/5) (by norm_num : 2 ≤ (2097751:ℝ))
    (by norm_num) (by norm_num) (theta_integral_at_of_prefix (by norm_num)
      (fun _ ht hu => dusartMinorant_le_primeCount_up_to_2097751 (by linarith) hu)) _ hx
  intro t ht
  have hl := log_le_log (by norm_num : (0:ℝ)<2^21) ((by norm_num : (2:ℝ)^21 ≤ 2097751).trans ht.1)
  rw [log_pow] at hl; norm_num at hl
  exact mixed_theta_of_constant (by linarith [ht.1]) (by linarith only [hl,log_two_gt_d9]) (hθ t ht)

/-- Rescaling the frozen proper-prime-power estimate at 2^21 instead of 2^17 improves 0.8 to 0.31. -/
theorem psi_sub_theta_031 {x : ℝ} (hx : 2097152 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (31/100)*(x/(log x)^2) := by
  let w := (x/2097152)^((4:ℝ)⁻¹)
  have hw : 1 ≤ w := one_le_rpow ((le_div_iff₀ (by norm_num)).2 (by linarith)) (by norm_num)
  have hw0 : 0 < w := by linarith
  have hxw : x = 2097152*w^4 := by
    have hh := rpow_inv_natCast_pow (n := 4) (show 0 ≤ x/2097152 by linarith) (by decide)
    change w^4 = x/2097152 at hh
    rw [hh]; ring
  have hp := scaled_primePower_bound (show 131072 ≤ x by linarith) (show 1 ≤ 2*w by linarith)
    (show x = 131072*(2*w)^4 by rw [hxw]; ring)
  have hl := log_pos (show 1 < x by linarith)
  have hb : log (2097152:ℝ) = 21*log 2 := by rw [show (2097152:ℝ) = 2^21 by norm_num,log_pow]; norm_num
  have hL : log x ≤ (73/5)*w := by
    rw [hxw,log_mul (by norm_num) (pow_ne_zero _ hw0.ne'),hb,log_pow]; norm_num
    linarith only [log_le_sub_one_of_pos hw0,log_two_lt_d9,hw]
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hl)]
  calc _ ≤ 744*(2*w)^2 * (((73/5)*w)^2) :=
           mul_le_mul hp (pow_le_pow_left₀ hl.le hL _) (sq_nonneg _) (by positivity)
       _ ≤ (31/100:ℝ)*(2097152*w^4) := by nlinarith only [pow_nonneg hw0.le 4]
       _ = _ := by rw [hxw]

/-- Only one bounded, one-sided theta estimate remains on this route; its endpoint is not effective. -/
theorem exists_theta_471_obligation : ∃ U : ℝ, 2097751 ≤ U ∧ ∀ (_ : RH4),
    (∀ t ∈ Icc (2097751:ℝ) U, t-Chebyshev.theta t ≤ (471/100)*(t/(log t)^2)) →
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨U,hU,h⟩ := exists_fourFifths_prime_obligation
  exact ⟨U,hU,fun hr hθ => h hr (fun _ ht => fourFifths_of_theta_471 hθ (Ioo_subset_Icc_self ht))⟩

/-- The corresponding alternative psi constant is 4.4; the 0.31 proper-power correction is proved above. -/
theorem exists_psi_44_obligation : ∃ U : ℝ, 2097751 ≤ U ∧ ∀ (_ : RH4),
    (∀ t ∈ Icc (2097751:ℝ) U, t-Chebyshev.psi t ≤ (22/5)*(t/(log t)^2)) →
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨U,hU,h⟩ := exists_theta_471_obligation
  refine ⟨U,hU,fun hr hψ => h hr (fun t ht => ?_)⟩
  have hp := psi_sub_theta_031 (show 2097152 ≤ t by linarith [ht.1])
  linarith only [hψ t ht,hp]

end Fujii.PrimeRouteReview
