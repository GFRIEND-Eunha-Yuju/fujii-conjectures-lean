import PrimeRouteReview.FourFifths

/-! An explicit join, not an imported PNT or a new axiom. The finite pi table, the
RS75 psi estimate and the explicit theta tail are distinct input propositions with their
own endpoints. In particular no value of theta is read from a row of a pi table. -/
set_option maxRecDepth 4096
noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set EffectiveSquares DusartBound
open private weaken_count from PrimeRouteReview.Budget

/-- The largest error at the logarithmic endpoint is still covered by the *linear* log budget. -/
theorem rs75_mixed_budget {L : ℝ} (hL : 0 ≤ L) (hmax : L ≤ 434) :
    (0.00020211 : ℝ)*L^2 + 0.31 ≤ (1-4/5)*L + 9/5 := by
  have h : (0.00020211:ℝ)*L ≤ 1-4/5 := by linarith only [hmax]
  nlinarith only [mul_le_mul_of_nonneg_right h hL]

/-- Both closed endpoints satisfy all of the external estimates' domain restrictions. -/
theorem join_log_range {t : ℝ} (ht : t ∈ Icc ((2:ℝ)^35) ((2:ℝ)^626)) :
    exp 23 ≤ t ∧ log t ≤ 434 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2^35) ht.1
  have hlo := log_le_log (by norm_num : (0:ℝ)<2^35) ht.1
  have hhi := log_le_log ht0 ht.2
  rw [log_pow] at hlo hhi
  norm_num only [Nat.cast_ofNat] at hlo hhi
  exact ⟨(exp_le_exp.mpr (show 23 ≤ log t by linarith only [hlo,log_two_gt_d9])).trans (exp_log ht0).le,
    by linarith only [hhi,log_two_lt_d9]⟩

/-- RS75 is needed only on the middle band; its paper statement gives even a strict two-sided bound. -/
theorem mixed_of_rs75 {t : ℝ} (ht : t ∈ Icc ((2:ℝ)^35) ((2:ℝ)^626))
    (hψ : |Chebyshev.psi t-t| < 0.00020211*t) :
    t-(1-4/5)*(t/log t)-(9/5)*(t/(log t)^2) ≤ Chebyshev.theta t := by
  have ht1 : 1 < t := lt_of_lt_of_le (by norm_num : (1:ℝ)<2^35) ht.1
  have hl := log_pos ht1
  have hp := psi_sub_theta_031 ((by norm_num : (2097152:ℝ) ≤ 2^35).trans ht.1)
  have hs := (abs_lt.mp hψ).1
  apply mixed_theta_of_constant (A := 0.00020211*(log t)^2 + 0.31) ht1
    (rs75_mixed_budget hl.le (join_log_range ht).2)
  rw [add_mul, show 0.00020211*(log t)^2*(t/(log t)^2)=0.00020211*t by field_simp]
  linarith only [hs,hp]

/-- Separate one-sided consequence of the half-plane theorem's exact published theta bound. -/
theorem mixed_of_halfplane {t : ℝ} (ht1 : 1 < t)
    (hθ : |Chebyshev.theta t-t| ≤ t/(5*(log t)^2)) :
    t-(1-4/5)*(t/log t)-(9/5)*(t/(log t)^2) ≤ Chebyshev.theta t := by
  apply mixed_theta_of_constant (A := 1/5) ht1 (by linarith only [(log_pos ht1)])
  have he := (abs_le.mp hθ).1
  rw [show 1/5*(t/(log t)^2) = t/(5*(log t)^2) by ring]
  linarith only [he]

/-- Transport the frozen Abel anchor to any new certified endpoint. Keeping the endpoint
symbolic is important: this argument uses prime counts, not a theta table. -/
theorem count_from_mixed_band {B : ℝ} (hB : 2097751 ≤ B)
    (hgrid : ∀ t ∈ Ioc (2097751:ℝ) B, dusartMinorant t ≤ primeCount t)
    (hmixed : ∀ t : ℝ, B ≤ t → t-(1-4/5)*(t/log t)-(9/5)*(t/(log t)^2) ≤ Chebyshev.theta t)
    {x : ℝ} (hx : 599 ≤ x) : x/log x+(4/5)*x/(log x)^2 ≤ primeCount x := by
  have pref {t : ℝ} (hl : 599 ≤ t) (hu : t ≤ B) : dusartMinorant t ≤ primeCount t := by
    rcases le_or_gt t (2097751:ℝ) with hf | hf
    · exact dusartMinorant_le_primeCount_up_to_2097751 hl hf
    · exact hgrid t ⟨hf,hu⟩
  rcases le_or_gt x B with hf | hf
  · exact weaken_count (by linarith) (by norm_num) (pref hx hf)
  have hanch := theta_integral_at_of_prefix (show (131671:ℝ) ≤ B by linarith)
    (fun _ hl hu => pref (by linarith) hu)
  exact weak_count_with_abel_credit (c := 4/5) (d := 9/5) (by linarith) (by norm_num)
    (by norm_num) hanch (U := x) (fun t ht => hmixed t ht.1) ⟨hf.le,le_rfl⟩

/-- Combine a relative psi error on a closed band with an overlapping theta tail. The
psi-to-theta calculation is supplied at the band where its log budget holds. -/
theorem count_from_two_bands {B H : ℝ} (hB : 2097751 ≤ B)
    (grid : ∀ t ∈ Ioc (2097751:ℝ) B, dusartMinorant t ≤ primeCount t)
    (mid : ∀ t ∈ Icc B H, t-(1-4/5)*(t/log t)-(9/5)*(t/(log t)^2) ≤ Chebyshev.theta t)
    (tail : ∀ t : ℝ, H ≤ t → |Chebyshev.theta t-t| ≤ t/(5*(log t)^2))
    {x : ℝ} (hx : 599 ≤ x) : x/log x+(4/5)*x/(log x)^2 ≤ primeCount x :=
  count_from_mixed_band hB grid (fun t ht => (le_total t H).elim
    (fun hm => mid t ⟨ht,hm⟩)
    (fun hm => mixed_of_halfplane ((by norm_num : (1:ℝ) < 2097751).trans_le (hB.trans ht)) (tail t hm))) hx

/-- The whole count conclusion, including 599. There is no RH4 input here. -/
theorem fourFifths_of_explicit_join
    (grid : ∀ t ∈ Ioc (2097751:ℝ) ((2:ℝ)^35), dusartMinorant t ≤ primeCount t)
    (rs : ∀ t : ℝ, exp 23 ≤ t → t ≤ (2:ℝ)^626 → |Chebyshev.psi t-t| < 0.00020211*t)
    (tail : ∀ t : ℝ, (2:ℝ)^626 ≤ t → |Chebyshev.theta t-t| ≤ t/(5*(log t)^2))
    {x : ℝ} (hx : 599 ≤ x) : x/log x+(4/5)*x/(log x)^2 ≤ primeCount x :=
  count_from_two_bands (by norm_num : (2097751:ℝ) ≤ 2^35) grid
    (fun t hband => mixed_of_rs75 hband (rs t (join_log_range hband).1 hband.2)) tail hx

/-- The original two conclusions of Lemma 2.1, conditional on the three explicit estimates.
No global ordinary RH, and no pre-existing proof of the target, is used in this implication. -/
theorem lemma_two_one_of_explicit_join (h : RH4)
    (grid : ∀ t ∈ Ioc (2097751:ℝ) ((2:ℝ)^35), dusartMinorant t ≤ primeCount t)
    (rs : ∀ t : ℝ, exp 23 ≤ t → t ≤ (2:ℝ)^626 → |Chebyshev.psi t-t| < 0.00020211*t)
    (tail : ∀ t : ℝ, (2:ℝ)^626 ≤ t → |Chebyshev.theta t-t| ≤ t/(5*(log t)^2)) :
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨_,_,hc⟩ := exists_fourFifths_prime_obligation
  exact hc h (fun _ ht => fourFifths_of_explicit_join grid rs tail (by linarith [ht.1]))

end Fujii.PrimeRouteReview
