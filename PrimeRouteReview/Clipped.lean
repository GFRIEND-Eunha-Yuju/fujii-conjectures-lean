import PrimeRouteReview.Threshold

/-! Keep the paper's 0.003 loss but stop the exponential square layer at 16.
On the finite log-scale band [27,64] this reduces the largest prime argument
from X^(17/32) to sqrt(X) * 16^(1/(2a)). No new prime counts are used here. -/
noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set MeasureTheory Filter EffectiveSquares EffectiveAssembly DusartBound CubeBounds
open scoped Topology
open private tanC fullC lowerC pointC from PrimeRouteReview.WeakSquares
open private squareArgument_window from Fujii.DusartBound

private theorem upperClipped {a c y : ℝ} (ha : 10 ≤ a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hy : 0 < y) :
    (∫ u in Ioi (16:ℝ), tanC c (1/(2*a)) y u) ≤ (y+2)*17*exp (-16) := by
  let s := 1/(2*a)
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith)
  have hset : Ioi (16:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have hw : IntegrableOn (fun u : ℝ ↦ u*exp (-u)) (Ioi 16) := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num, rpow_one, mul_comm] using
      (GammaIntegral_convergent (by norm_num : (0:ℝ) < 2)).mono_set hset
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ ↦ -((1+x)*exp (-x))) (u*exp (-u)) u := by
    convert (((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)).mul (hasDerivAt_id u).neg.exp).neg using 1
    · funext x; simp [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, id_eq]
    · simp [id_eq]; ring
  have hx : Tendsto (fun u : ℝ ↦ u*exp (-u)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlim : Tendsto (fun u : ℝ ↦ -((1+u)*exp (-u))) atTop (𝓝 0) := by
    simpa only [Pi.neg_apply, Pi.add_apply, add_mul, one_mul, add_zero, neg_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.add hx).neg
  have heval : (∫ u : ℝ in Ioi 16, u*exp (-u)) = 17*exp (-16) := by
    convert integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hd u) hw hlim using 1 ; ring
  calc
    _ ≤ ∫ u : ℝ in Ioi 16, (y+2)*(u*exp (-u)) := by
      apply setIntegral_mono_on ((fullC ha hc hy).1.mono_set hset) (hw.const_mul _) measurableSet_Ioi
      intro u hu
      have h1 : 1 ≤ u := (by norm_num : (1:ℝ) ≤ 16).trans hu.le
      have h0 := zero_le_one.trans h1
      have hl := log_nonneg h1
      have hnon : 0 ≤ (2+8*c/y)*s*log u := by positivity
      have ht : u^s ≤ u := (rpow_le_rpow_of_exponent_le h1 hs1).trans_eq (rpow_one u)
      calc tanC c s y u ≤ (exp (-u)*u^s)*(y+2) :=
             mul_le_mul_of_nonneg_left (by linarith only [hnon, hc1]) (by positivity)
           _ ≤ (exp (-u)*u)*(y+2) := by gcongr
           _ = _ := by ring
    _ = _ := by rw [integral_const_mul, heval]; ring

/-- Both omitted tails together cost less than 0.003 even when the upper cutoff is only 16. -/
theorem clipped_tail_budget {a y : ℝ} (ha : 10 ≤ a) (hl : 27 ≤ y) (hr : y ≤ 64) :
    (y+2+(2+8/y)*(y/32+1/20))*exp (-(2*a+1)*y/32) + (y+2)*17*exp (-16) < 0.003 := by
  have hy : 0 < y := by linarith
  have h8 : 8/y ≤ 1 := (div_le_iff₀ hy).mpr (by linarith)
  have h1 : 2+8/y ≤ 3 := by linarith only [h8]
  have h2 : y/32+1/20 ≤ 21/10 := by linarith only [hr]
  have h3 := mul_le_mul h1 h2 (by positivity : 0 ≤ y/32+1/20) (by norm_num : (0:ℝ) ≤ 3)
  have h4 : y+2+(2+8/y)*(y/32+1/20) ≤ 73 := by linarith only [hr,h3]
  have hay := mul_le_mul_of_nonneg_right ha hy.le
  have he : exp (-(2*a+1)*y/32) ≤ exp (-17) := exp_le_exp.mpr (by linarith only [hay,hl])
  have h5 := mul_le_mul h4 he (exp_pos _).le (by norm_num : (0:ℝ) ≤ 73)
  have h6 : (y+2)*17*exp (-16) ≤ (66:ℝ)*17*exp (-16) := by gcongr ; linarith
  have h7 : (73:ℝ)*exp (-17)+66*17*exp (-16) < 0.003 := by
    dyadic_interval (native := false) [prec := 40]
  linarith only [h5,h6,h7]

private theorem clipped_tangent {a c y : ℝ} (ha : 10 ≤ a) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hl : 27 ≤ y) (hr : y ≤ 64) : (y+2*c)*squareMean a - 0.003 <
    ∫ u in Icc (exp (-(a*y)/16)) 16, tanC c (1/(2*a)) y u := by
  let L := exp (-(a*y)/16)
  let f := tanC c (1/(2*a)) y
  have ha0 : 0 < a := by linarith
  have hy : 0 < y := by linarith
  have hL : L ≤ 1 := exp_le_one_iff.mpr (by nlinarith only [mul_pos ha0 hy])
  obtain ⟨hi,hf⟩ := fullC ha hc hy
  have hIL : IntegrableOn f (Ioi L) := hi.mono_set (Ioi_subset_Ioi (exp_pos _).le)
  have hIU : IntegrableOn f (Ioi (16:ℝ)) := hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have h1 := intervalIntegral.integral_interval_add_Ioi hi hIL
  have h2 := intervalIntegral.integral_interval_add_Ioi hIL hIU
  rw [intervalIntegral.integral_of_le (hL.trans (by norm_num : (1:ℝ) ≤ 16)),
    ← integral_Icc_eq_integral_Ioc] at h2
  linarith only [hf,h1,h2,lowerC ha hc hc1 hy, upperClipped ha hc hc1 hy, clipped_tail_budget ha hl hr]

/-- The shortened real prime window works for each fixed second coefficient, including 1. -/
theorem weakSquare_of_clipped {a c X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X)
    (hl : 27 ≤ log X) (hr : log X ≤ 64) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : ∀ t : ℝ, exp (15*log X/32) ≤ t → t ≤ squareArgument a X 16 →
      t/log t + c*t/(log t)^2 ≤ primeCount t) : WeakSquareAt c a X := by
  let y := log X
  let L := exp (-(a*y)/16)
  let k := sqrt X/y^2
  let f := tanC c (1/(2*a)) y
  have ha0 : 0 < a := by linarith
  have hx1 : 1 < X := lt_of_lt_of_le (by norm_num) hX
  have hx0 := zero_lt_one.trans hx1
  have hy := log_pos hx1
  have hL : 0 < L := exp_pos _
  have htop : 16 ≤ exp (a*y/16) := by
    have hay := mul_le_mul_of_nonneg_right ha hy.le
    exact le_trans (by dsimp [y] at *; linarith only [hl,hay]) (Real.add_one_le_exp _)
  have hk : 0 ≤ k := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  have hf : IntegrableOn f (Icc L 16) := (fullC ha hc hy).1.mono_set fun _ hu ↦ hL.trans_le hu.1
  obtain ⟨hi,hb⟩ := primeCount_square_window (L := L) (U := 16) (by linarith : 1 ≤ a) hx0 hL.le
  have hcmp : (∫ u in Icc L 16, k*f u) ≤ ∫ u in Icc L 16,
      (1/2:ℝ)*(exp (-u)*primeCount (squareArgument a X u)) := by
    apply setIntegral_mono_on (hf.const_mul _) (hi.const_mul _) measurableSet_Icc
    intro u hu
    have hw := (squareArgument_window ha0 hx0 ⟨hu.1,hu.2.trans htop⟩).1
    have ht := (by norm_num : (1:ℝ) < 599).trans
      ((LargeScaleArithmetic.square_cutoff_gt_599 (log_le_log (by norm_num) hX)).trans_le hw)
    have hend : squareArgument a X u ≤ squareArgument a X 16 :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (hL.le.trans hu.1) hu.2 (by positivity)) (sqrt_nonneg X)
    rw [one_div_mul_eq_div]
    exact (pointC hc hx1 (hL.trans_le hu.1) ht).trans (by gcongr; exact hp _ hw hend)
  rw [integral_const_mul, integral_const_mul] at hcmp
  have hm := mul_le_mul_of_nonneg_left (clipped_tangent ha hc hc1 hl hr).le hk
  change k*((y+2*c)*squareMean a-0.003) ≤ k*∫ u in Icc L 16, f u at hm
  change k*((y+2*c)*squareMean a-0.003) - 1/2 ≤ oddPrimeSquares a X/2
  linarith only [hm,hcmp,hb]

/-- A prime prefix ending at 2^k reaches scale 2^(2k-2/5) on this band. -/
theorem clipped_prefix {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) (hl : 27 ≤ log X)
    (hr : log X ≤ 64) (k : ℕ) (hcap : X ≤ (2:ℝ) ^ (2*(k:ℝ)-2/5))
    (hp : ∀ t : ℝ, 599 ≤ t → t ≤ (2:ℝ)^k → dusartMinorant t ≤ primeCount t) : SquareLowerAt a X := by
  have hx0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have ha0 : 0 < a := by linarith
  have hs : 1/(2*a) ≤ 1/20 := (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<20)).mpr (by linarith)
  have h16 : log (16:ℝ) = 4*log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
  have hb := log_le_log hx0 hcap
  rw [log_rpow (by norm_num : (0:ℝ)<2)] at hb
  have harg : squareArgument a X 16 ≤ (2:ℝ)^k := by
    apply (log_le_log_iff (mul_pos (sqrt_pos_of_pos hx0) (rpow_pos_of_pos (by norm_num) _)) (by positivity)).mp
    rw [log_mul (sqrt_pos_of_pos hx0).ne' (rpow_pos_of_pos (by norm_num : (0:ℝ)<16) _).ne',
      log_sqrt hx0.le, log_rpow (by norm_num : (0:ℝ)<16), h16, log_pow]
    have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ 4*log 2 by positivity)
    linarith only [hb,h]
  have hw := weakSquare_of_clipped ha hX hl hr (c := 1) (by norm_num) le_rfl (by
    intro t ht hu
    simpa only [one_mul,dusartMinorant] using hp t
      ((LargeScaleArithmetic.square_cutoff_gt_599 (log_le_log (by norm_num) hX)).le.trans ht) (hu.trans harg))
  simpa only [WeakSquareAt, SquareLowerAt, mul_one] using hw

private theorem clipped_cases {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) (k : ℕ)
    (hk : k ≤ 35) (hcap : X ≤ (2:ℝ)^(2*(k:ℝ)-2/5))
    (hp : ∀ t : ℝ, 599 ≤ t → t ≤ (2:ℝ)^k → dusartMinorant t ≤ primeCount t) : SquareLowerAt a X := by
  rcases le_or_gt X ((2:ℝ)^39) with hsmall | hlarge
  · exact squareLowerAt_up_to_two_pow_39 ha hX hsmall
  have hy := log_le_log (lt_of_lt_of_le (by norm_num) hX) hcap
  rw [log_rpow (by norm_num : (0:ℝ)<2)] at hy
  have hy' := log_lt_log (by norm_num) hlarge
  rw [log_pow] at hy'; norm_num at hy'
  have hk' : (k:ℝ) ≤ 35 := by exact_mod_cast hk
  have hb := mul_le_mul_of_nonneg_right hk' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  exact clipped_prefix ha hX (by linarith only [hy',log_two_gt_d9])
    (by linarith only [hy,hb,log_two_lt_d9]) k hcap hp

/-- No ordinary RH or new count above 2097751 is needed at any X through 2^(208/5). -/
theorem squareLowerAt_two_pow_41p6 {a X : ℝ} (ha : 10 ≤ a) (hx : (10:ℝ)^6 ≤ X)
    (hu : X ≤ (2:ℝ)^(208/5:ℝ)) : SquareLowerAt a X := by
  exact clipped_cases ha hx 21 (by decide) (by norm_num; exact hu) (fun t h₁ h₂ ↦
    dusartMinorant_le_primeCount_up_to_2097751 h₁ (h₂.trans (by norm_num)))

/-- Corresponding critical race margin from RH4 alone on this closed effective band. -/
theorem margin_two_pow_41p6 (h : RH4) {X : ℝ} (hx : (10:ℝ)^6 ≤ X) (hu : X ≤ (2:ℝ)^(208/5:ℝ)) :
    expRace alphaStar X < -0.8*sqrt X/(log X)^2 :=
  expRace_large_of_inputs (alphaStar_spec h).1.1.le hx (criticalMangoldt h (lt_of_lt_of_le (by norm_num) hx))
    (squareLowerAt_two_pow_41p6 (alphaStar_spec h).1.1.le hx hu) (alphaStar_isLUB_oscillation h)

/-- This one is conditional on interpreting the finite grid as Lean prime counts, unlike k=21. -/
theorem squareLowerAt_two_pow_69p6_of_grid {a X : ℝ} (ha : 10 ≤ a) (hx : (10:ℝ)^6 ≤ X)
    (hu : X ≤ (2:ℝ)^(348/5:ℝ))
    (hp : ∀ t ∈ Ioc (2097751:ℝ) ((2:ℝ)^35), dusartMinorant t ≤ primeCount t) : SquareLowerAt a X := by
  apply clipped_cases ha hx 35 (by decide) (by norm_num; exact hu)
  intro t hlo hhi
  rcases le_or_gt t (2097751:ℝ) with hs | hs
  · exact dusartMinorant_le_primeCount_up_to_2097751 hlo hs
  · exact hp t ⟨hs,hhi⟩

end Fujii.PrimeRouteReview
