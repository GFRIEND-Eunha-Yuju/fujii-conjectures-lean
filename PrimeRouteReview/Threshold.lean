import PrimeRouteReview.Budget
import Fujii.DusartTail

noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set MeasureTheory EffectiveSquares EffectiveAssembly LargeScaleArithmetic DusartBound
open private logTerm_deriv from Fujii.DusartBound

/-- At any chosen overlap B it suffices to have one-sided theta error (1-c)t/log t.
The interval [B,U] may be bounded. The prefix is used only for one Abel boundary value. -/
theorem weak_count_of_theta_segment {B U c : ℝ} (hB : 131671 ≤ B) (hc : -1 ≤ c)
    (hp : ∀ t : ℝ, 131671 ≤ t → t ≤ B → dusartMinorant t ≤ primeCount t)
    (hθ : ∀ t ∈ Icc B U, t-(1-c)*(t/log t) ≤ Chebyshev.theta t) {x : ℝ} (hx : x ∈ Icc B U) :
    x/log x + c*x/(log x)^2 ≤ primeCount x := by
  have hcx := hx.1
  have hB1 : 1 < B := by linarith
  let f := fun t : ℝ => Chebyshev.theta t/(t*(log t)^2)
  let g := fun t : ℝ => 1/(log t)^2-2/(log t)^3
  let H := fun t : ℝ => t/(log t)^2
  have hi : IntervalIntegrable g volume B x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcx]; intro t ht
    have ht1 := hB1.trans_le ht.1
    have ht0 := (zero_lt_one.trans ht1).ne'; have hl := (log_pos ht1).ne'
    exact (show ContinuousAt g t by dsimp [g]; fun_prop (disch := first | assumption | positivity)).continuousWithinAt
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := g) (a := B) (b := x)
    (fun t ht => by rw [uIcc_of_le hcx] at ht; have hd := logTerm_deriv 1 (hB1.trans_le ht.1); norm_num [H,g] at hd ⊢; exact hd) hi
  have hi2 {u : ℝ} (hu : 2 ≤ u) : IntervalIntegrable f volume 2 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr (Chebyshev.integrableOn_theta_div_id_mul_log_sq u)
  have h2c : (2:ℝ) ≤ B := by linarith
  have h2x := h2c.trans hcx
  have hif : IntervalIntegrable f volume B x := (hi2 h2x).mono_set (by
    rw [uIcc_of_le hcx,uIcc_of_le h2x]; exact Icc_subset_Icc_left h2c)
  have hcomp := intervalIntegral.integral_mono_on hcx hi hif (by
    intro t ht
    have ht1 := hB1.trans_le ht.1
    have ht0 := zero_lt_one.trans ht1; have hl := log_pos ht1
    calc g t ≤ (t-(1-c)*(t/log t))/(t*(log t)^2) := by
           apply sub_nonneg.mp
           rw [show (t-(1-c)*(t/log t))/(t*(log t)^2)-g t = (1+c)/(log t)^3 by dsimp [g]; field_simp; ring]
           exact div_nonneg (by linarith) (by positivity)
         _ ≤ f t := div_le_div_of_nonneg_right (hθ t ⟨ht.1,ht.2.trans hx.2⟩) (by positivity))
  rw [hg] at hcomp
  have hx1 := hB1.trans_le hcx
  have hxθ := div_le_div_of_nonneg_right (hθ x hx) (log_pos hx1).le
  have hxcnt := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2x
  have hccnt := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2c
  change primeCount x = Chebyshev.theta x / log x + ∫ t in 2..x, f t at hxcnt
  change primeCount B = Chebyshev.theta B / log B + ∫ t in 2..B, f t at hccnt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi2 h2c) hif
  have ha := theta_integral_at_of_prefix hB hp
  have hz : 0 ≤ (9/5:ℝ)*(B/(log B)^3) := by have := log_pos hB1; have := zero_lt_one.trans hB1; positivity
  calc x/log x + c*x/(log x)^2 = (x-(1-c)*(x/log x))/log x + H x := by dsimp [H]; ring
       _ ≤ primeCount x := by dsimp [H] at *; linarith only [hxθ,hcomp,hxcnt,hccnt,hsplit,ha,hz]

/-- Algebraically expose the exact unconditional PNT error/threshold contract. Uniformity of
C and T is required; neither constant is inferred from a qualitative big-O. -/
theorem theta_of_effective_error {c A x : ℝ} (hx : 1 < x)
    (hA : A ≤ (1-c)*log x) (he : x-Chebyshev.theta x ≤ A*(x/(log x)^2)) :
    x-(1-c)*(x/log x) ≤ Chebyshev.theta x := by
  have hl := log_pos hx
  have ht := zero_lt_one.trans hx
  have hm := mul_le_mul_of_nonneg_right hA (show 0 ≤ x/(log x)^2 by positivity)
  rw [show (1-c)*log x*(x/(log x)^2) = (1-c)*(x/log x) by field_simp] at hm
  linarith

/-- Handoff at t=2^35: two-thirds beyond this point suffices together with the original
coefficient on the finite prefix. This theorem does NOT assert either new pi estimate. -/
theorem lemma_two_one_of_split_prime_count (h : RH4)
    (hp : ∀ t ∈ Ioc (2097751:ℝ) ((2:ℝ)^35), dusartMinorant t ≤ primeCount t)
    (hπ : ∀ t : ℝ, (2:ℝ)^35 < t → t/log t + (2/3)*t/(log t)^2 ≤ primeCount t) :
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  have hall {X : ℝ} (hx : (10:ℝ)^6 ≤ X) : expRace alphaStar X < -0.8*sqrt X/(log X)^2 := by
    have hpt {t : ℝ} (ht : 599 ≤ t) (hu : t ≤ (2:ℝ)^35) : dusartMinorant t ≤ primeCount t := by
      rcases le_or_gt t (2097751:ℝ) with hs | hs
      · exact dusartMinorant_le_primeCount_up_to_2097751 ht hs
      · exact hp t ⟨hs,hu⟩
    have hlo := (square_cutoff_gt_599 (log_le_log (by norm_num) hx)).le
    rcases le_or_gt (exp (17*log X/32)) ((2:ℝ)^35) with hs | hs
    · exact expRace_large_of_inputs (alphaStar_spec h).1.1.le hx (criticalMangoldt h (lt_of_lt_of_le (by norm_num) hx))
        (squareLowerAt_of_window (alphaStar_spec h).1.1.le hx (fun _ hl hr => hpt (hlo.trans hl) (hr.trans hs)))
        (alphaStar_isLUB_oscillation h)
    have hlog := log_lt_log (by norm_num) hs
    rw [log_pow,log_exp] at hlog; norm_num at hlog
    apply margin_twoThirds_of_window h hx (by linarith [log_two_gt_d9])
    intro t hl _
    rcases le_or_gt t ((2:ℝ)^35) with hu | hu
    · apply le_trans _ (hpt (hlo.trans hl) hu)
      unfold dusartMinorant
      have ht := (exp_pos _).le.trans hl
      gcongr; linarith
    · exact hπ t hu
  refine ⟨?_,fun _ hx => hall hx⟩
  intro X hX
  rcases le_or_gt X ((10:ℝ)^6) with hs | hs
  · exact expRace_finite_scales (alphaStar_spec h).1.1.le (alphaStar_spec h).1.2.le hX (by norm_num at hs; exact hs)
  · exact (hall hs.le).trans (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sqrt_pos_of_pos hX))
      (sq_pos_of_pos (log_pos (lt_trans (by norm_num) hs))))

/-- Combine the effective finite handoff with the non-effective unconditional tail: only the
open, bounded interval in the second hypothesis can still require the two-thirds estimate. -/
theorem exists_split_bounded : ∃ U : ℝ, (2:ℝ)^35 ≤ U ∧ ∀ (_ : RH4),
    (∀ t ∈ Ioc (2097751:ℝ) ((2:ℝ)^35), dusartMinorant t ≤ primeCount t) →
    (∀ t ∈ Ioo ((2:ℝ)^35) U, t/log t + (2/3)*t/(log t)^2 ≤ primeCount t) →
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 eventually_dusartMinorant_le_primeCount
  refine ⟨max ((2:ℝ)^35) b, le_max_left .., ?_⟩
  intro h hp hs
  apply lemma_two_one_of_split_prime_count h hp
  intro t ht
  rcases lt_or_ge t (max ((2:ℝ)^35) b) with hu | hu
  · exact hs t ⟨ht,hu⟩
  · apply le_trans _ (hb t ((le_max_right ..).trans hu))
    unfold dusartMinorant
    have h0 : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 2^35) ht.le
    gcongr; linarith

end Fujii.PrimeRouteReview
