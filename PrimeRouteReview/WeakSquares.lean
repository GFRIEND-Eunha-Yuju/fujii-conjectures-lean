import Fujii.DusartBound

/-! A fixed second coefficient in the ordinary prime lower bound. The entire
window argument is for real arguments, with inclusive counting. We reuse the
original numerical tail enclosures, not the original pointwise Dusart premise.
Frozen private estimates are opened by Lean's source-level `open private`.
-/
noncomputable section
namespace Fujii.PrimeRouteReview
open Set Real MeasureTheory Filter CubeBounds EffectiveAssembly EffectiveSquares LargeScaleArithmetic
open scoped Topology
open private squareArgument_window from Fujii.DusartBound
open private lower_tangent_tail from Fujii.EffectiveSquares

/-- The only ordinary prime input at a given scale. -/
def WeakWindow (c X : ℝ) : Prop := ∀ t : ℝ,
    exp (15*log X/32) ≤ t → t ≤ exp (17*log X/32) → t/log t + c*t/(log t)^2 ≤ primeCount t

/-- The half-square conclusion; at `c=1` this is the frozen `SquareLowerAt`. -/
def WeakSquareAt (c a X : ℝ) : Prop := sqrt X/(log X)^2 *
    ((log X + 2*c)*squareMean a - 0.003) - 1/2 ≤ oddPrimeSquares a X/2

private def tanC (c s y u : ℝ) := exp (-u)*u^s*(y+2*c-(2+8*c/y)*s*log u)

private theorem fullC {a c y : ℝ} (ha : 10 ≤ a) (hc : 0 ≤ c) (hy : 0 < y) :
    IntegrableOn (tanC c (1/(2*a)) y) (Ioi 0) ∧
    (y+2*c)*squareMean a ≤ ∫ u in Ioi 0, tanC c (1/(2*a)) y u := by
  let s := 1/(2*a)
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hp : 0 < 1+s := by linarith
  have hw : IntegrableOn (fun u : ℝ => exp (-u)*u^s) (Ioi 0) := by
    simpa only [add_sub_cancel_left] using GammaIntegral_convergent hp
  have hl := squareLogMoment_neg ha
  have hm : IntegrableOn (fun u : ℝ => u^s*(log u*exp (-u))) (Ioi 0) :=
    Integrable.of_integral_ne_zero hl.ne
  have he : tanC c s y = fun u => (y+2*c)*(exp (-u)*u^s) -
      ((2+8*c/y)*s)*(u^s*(log u*exp (-u))) := by funext u; unfold tanC; ring
  have hg : (∫ u : ℝ in Ioi 0, exp (-u)*u^s) = squareMean a := by
    simpa only [squareMean, add_sub_cancel_left] using (Real.Gamma_eq_integral hp).symm
  change IntegrableOn (tanC c s y) (Ioi 0) ∧ _ ≤ ∫ u in Ioi 0, tanC c s y u
  rw [he]; refine ⟨(hw.const_mul _).sub (hm.const_mul _), ?_⟩
  rw [integral_sub (hw.const_mul _) (hm.const_mul _), integral_const_mul, integral_const_mul, hg]
  have hneg := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2+8*c/y)*s) hl.le
  linarith only [hneg]

/-- Below one the weakened tangent is pointwise at most the original one. -/
private theorem lowerC {a c y : ℝ} (ha : 10 ≤ a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hy : 0 < y) :
    (∫ u in 0..exp (-(a*y)/16), tanC c (1/(2*a)) y u) ≤
    (y+2+(2+8/y)*(y/32+1/20))*exp (-(2*a+1)*y/32) := by
  let L := exp (-(a*y)/16)
  let s := 1/(2*a)
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hL : 0 < L := exp_pos _
  have hL1 : L ≤ 1 := exp_le_one_iff.mpr (by nlinarith only [mul_pos ha0 hy])
  have old : tanC 1 s y = squareTangent s y := by funext u; simp [tanC, squareTangent]
  apply le_trans _ (lower_tangent_tail ha hy)
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le, ← old]
  apply setIntegral_mono_on ((fullC ha hc hy).1.mono_set Ioc_subset_Ioi_self)
    ((fullC ha (by norm_num : (0:ℝ) ≤ 1) hy).1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
  intro u hu
  have hu0 := hu.1
  have hlu := log_nonpos hu0.le (hu.2.trans hL1)
  unfold tanC; apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk : 2+8*c/y ≤ 2+8*1/y := by gcongr
  have hlog := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hk hs.le) hlu
  linarith only [hlog, hc1]

/-- Above one the crude first exponential moment dominates *every* coefficient in [0,1]. -/
private theorem upperC {a c y : ℝ} (ha : 10 ≤ a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hy : 0 < y) :
    (∫ u in Ioi (exp (a*y/16)), tanC c (1/(2*a)) y u) ≤
    (y+2)*(1+exp (a*y/16))*exp (-exp (a*y/16)) := by
  let U := exp (a*y/16)
  let s := 1/(2*a)
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith)
  have hU1 : 1 ≤ U := one_le_exp_iff.mpr (by positivity)
  have hset : Ioi U ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (zero_le_one.trans hU1)
  have hw : IntegrableOn (fun u : ℝ => u*exp (-u)) (Ioi U) := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num, rpow_one, mul_comm] using
      (GammaIntegral_convergent (by norm_num : (0:ℝ) < 2)).mono_set hset
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => -((1+x)*exp (-x))) (u*exp (-u)) u := by
    convert (((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)).mul (hasDerivAt_id u).neg.exp).neg using 1
    · funext x; simp [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, id_eq]
    · simp [id_eq]; ring
  have hx : Tendsto (fun u : ℝ => u*exp (-u)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlim : Tendsto (fun u : ℝ => -((1+u)*exp (-u))) atTop (𝓝 0) := by
    simpa only [Pi.neg_apply, Pi.add_apply, add_mul, one_mul, add_zero, neg_zero] using (tendsto_exp_neg_atTop_nhds_zero.add hx).neg
  have heval : (∫ u : ℝ in Ioi U, u*exp (-u)) = (1+U)*exp (-U) := by
    simpa only [zero_sub, neg_neg] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hw hlim
  calc
    _ ≤ ∫ u : ℝ in Ioi U, (y+2)*(u*exp (-u)) := by
      apply setIntegral_mono_on ((fullC ha hc hy).1.mono_set hset) (hw.const_mul _) measurableSet_Ioi
      intro u hu
      have h1 := hU1.trans hu.le
      have h0 := zero_le_one.trans h1
      have hl := log_nonneg h1
      have hnon : 0 ≤ (2+8*c/y)*s*log u := by positivity
      have ht : u^s ≤ u := (rpow_le_rpow_of_exponent_le h1 hs1).trans_eq (rpow_one u)
      calc tanC c s y u ≤ (exp (-u)*u^s)*(y+2) :=
             mul_le_mul_of_nonneg_left (by linarith only [hnon, hc1]) (by positivity)
           _ ≤ (exp (-u)*u)*(y+2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (exp_pos _).le) (by positivity)
           _ = _ := by ring
    _ = _ := by rw [integral_const_mul, heval]; ring

private theorem windowC {a c y : ℝ} (ha : 10 ≤ a) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hy : log ((10:ℝ)^6) ≤ y) : (y+2*c)*squareMean a - 0.003 <
    ∫ u in Icc (exp (-(a*y)/16)) (exp (a*y/16)), tanC c (1/(2*a)) y u := by
  let L := exp (-(a*y)/16)
  let U := exp (a*y/16)
  let f := tanC c (1/(2*a)) y
  have ha0 : 0 < a := by linarith
  have hy0 := (log_pos (by norm_num : (1:ℝ) < 10^6)).trans_le hy
  have hLU : L ≤ U := exp_le_exp.mpr (by nlinarith only [mul_pos ha0 hy0])
  obtain ⟨hI, hF⟩ := fullC ha hc hy0
  have hL : IntegrableOn f (Ioi L) := hI.mono_set (Ioi_subset_Ioi (exp_pos _).le)
  have hU : IntegrableOn f (Ioi U) := hI.mono_set (Ioi_subset_Ioi (exp_pos _).le)
  have h1 := intervalIntegral.integral_interval_add_Ioi hI hL
  have h2 := intervalIntegral.integral_interval_add_Ioi hL hU
  rw [intervalIntegral.integral_of_le hLU, ← integral_Icc_eq_integral_Ioc] at h2
  linarith only [hF, h1, h2, lowerC ha hc hc1 hy0, upperC ha hc hc1 hy0, square_tails_lt_0003 ha hy]

private theorem pointC {a X u c : ℝ} (hc : 0 ≤ c) (hX : 1 < X) (hu : 0 < u) (ht : 1 < squareArgument a X u) :
    sqrt X/(log X)^2 * tanC c (1/(2*a)) (log X) u ≤
    exp (-u)*(squareArgument a X u/log (squareArgument a X u) + c*squareArgument a X u/(log (squareArgument a X u))^2)/2 := by
  let s := 1/(2*a)
  let y := log X
  let t := squareArgument a X u
  have hy : 0 < y := log_pos hX
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hl : log t = y/2 + s*log u := by
    dsimp [t, squareArgument, s, y]
    rw [log_mul (sqrt_pos_of_pos (zero_lt_one.trans hX)).ne' (rpow_pos_of_pos hu _).ne', log_sqrt (zero_lt_one.trans hX).le, log_rpow hu]
  have hcomp {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
      (1/b-(d-b)/b^2) + c*(1/b^2-2*(d-b)/b^3) ≤ 1/d+c*(1/d^2) := by
    apply add_le_add
    · field_simp; nlinarith only [sq_nonneg (d-b)]
    · apply mul_le_mul_of_nonneg_left _ hc
      field_simp; nlinarith only [mul_nonneg (sq_nonneg (d-b)) (show 0 ≤ 2*d+b by linarith)]
  calc _ = (exp (-u)*t/2)*((1/(y/2)-(log t-y/2)/(y/2)^2)+c*(1/(y/2)^2-2*(log t-y/2)/(y/2)^3)) := by
         rw [hl]; change sqrt X/y^2 * (exp (-u)*u^s*(y+2*c-(2+8*c/y)*s*log u)) = (exp (-u)*(sqrt X*u^s)/2)*_
         field_simp; ring
       _ ≤ (exp (-u)*t/2)*(1/log t+c*(1/(log t)^2)) :=
         mul_le_mul_of_nonneg_left (hcomp (show 0 < y/2 by positivity) (log_pos ht)) (by positivity)
       _ = _ := by change _ = exp (-u)*(t/log t+c*t/(log t)^2)/2; ring

/-- No RH assumption: a weak lower bound on the moving window suffices for weakened squares. -/
theorem weakSquare_of_window {a c X : ℝ} (ha : 10 ≤ a) (hx : (10:ℝ)^6 ≤ X)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hπ : WeakWindow c X) : WeakSquareAt c a X := by
  let y := log X
  let L := exp (-(a*y)/16)
  let U := exp (a*y/16)
  let k := sqrt X/y^2
  let f := tanC c (1/(2*a)) y
  have ha0 : 0 < a := by linarith
  have hX1 : 1 < X := lt_of_lt_of_le (by norm_num) hx
  have hXp := zero_lt_one.trans hX1
  have hL : 0 < L := exp_pos _
  have hy : log ((10:ℝ)^6) ≤ y := log_le_log (by norm_num) hx
  have hk : 0 ≤ k := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  have hf : IntegrableOn f (Icc L U) := (fullC ha hc (log_pos hX1)).1.mono_set fun _ hu => hL.trans_le hu.1
  obtain ⟨hi, hb⟩ := primeCount_square_window (L := L) (U := U) (by linarith : 1 ≤ a) hXp hL.le
  have hcmp : (∫ u in Icc L U, k*f u) ≤ ∫ u in Icc L U, (1/2:ℝ)*(exp (-u)*primeCount (squareArgument a X u)) := by
    apply setIntegral_mono_on (hf.const_mul _) (hi.const_mul _) measurableSet_Icc
    intro u hu
    have hw := squareArgument_window ha0 hXp hu
    have ht : 1 < squareArgument a X u := (show (1:ℝ) < 599 by norm_num).trans ((square_cutoff_gt_599 hy).trans_le hw.1)
    rw [one_div_mul_eq_div]
    exact (pointC hc hX1 (hL.trans_le hu.1) ht).trans (by gcongr; exact hπ _ hw.1 hw.2)
  rw [integral_const_mul, integral_const_mul] at hcmp
  have hm := mul_le_mul_of_nonneg_left (windowC ha hc hc1 hy).le hk
  change k*((y+2*c)*squareMean a-0.003) ≤ k*∫ u in Icc L U, f u at hm
  change k*((y+2*c)*squareMean a-0.003) - 1/2 ≤ oddPrimeSquares a X/2
  linarith only [hm, hcmp, hb]

end Fujii.PrimeRouteReview
