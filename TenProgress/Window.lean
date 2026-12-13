import TenProgress.CountScale

/-! The prime 2 is removed *after* comparing with the actual prime count, so its
half-unit allowance is never multiplied by the coefficient on the minorant.
The two local pointwise comparisons are retained from Fujii/DusartBound.lean,
base 5d9f148ac2dbec9cfbda79d3e1dc660172a4a04b. -/
noncomputable section
namespace Fujii.TenProgress
open MeasureTheory Real Set EffectiveAssembly EffectiveSquares CubeBounds

/-- The two endpoints of the square-layer argument are independent of `a`. -/
private lemma squareArgument_window {a X u : ℝ} (ha : 0 < a) (hX : 0 < X)
    (hu : u ∈ Icc (exp (-(a*log X)/16)) (exp (a*log X/16))) :
    exp (15*log X/32) ≤ squareArgument a X u ∧ squareArgument a X u ≤ exp (17*log X/32) := by
  have hs := sqrt_pos_of_pos hX
  have he (k : ℝ) : squareArgument a X (exp (k*a*log X/16)) = exp ((16+k)*log X/32) := by
    rw [squareArgument, ← Real.exp_mul, ← exp_log hs, ← exp_add, log_sqrt hX.le]
    congr 1
    field_simp
    ring
  have hm {s t : ℝ} (hs' : 0 ≤ s) (hst : s ≤ t) : squareArgument a X s ≤ squareArgument a X t :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs' hst (by positivity)) (sqrt_nonneg X)
  constructor
  · have hl : squareArgument a X (exp (-(a*log X)/16)) = exp (15*log X/32) := by convert he (-1) using 1 <;> norm_num
    rw [← hl]; exact hm (exp_pos _).le hu.1
  · have hr : squareArgument a X (exp (a*log X/16)) = exp (17*log X/32) := by convert he 1 using 1 <;> norm_num
    rw [← hr]; exact hm ((exp_pos _).le.trans hu.1) hu.2

/-- Pointwise comparison of the tangent with the smooth minorant. -/
private lemma tangent_at_prime_argument {a X u : ℝ} (hX : 1 < X) (hu : 0 < u)
    (ht : 1 < squareArgument a X u) :
    sqrt X / (log X)^2 * squareTangent (1/(2*a)) (log X) u ≤
      exp (-u)*dusartMinorant (squareArgument a X u)/2 := by
  let s := 1/(2*a)
  let y := log X
  let t := squareArgument a X u
  have hy := log_pos hX
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : log t = y/2 + s*log u := by
    dsimp [t, squareArgument, s, y]
    rw [log_mul (sqrt_pos_of_pos (zero_lt_one.trans hX)).ne' (rpow_pos_of_pos hu _).ne', log_sqrt (zero_lt_one.trans hX).le, log_rpow hu]
  have hcomp {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
      (1/b - (d-b)/b^2) + (1/b^2 - 2*(d-b)/b^3) ≤ 1/d + 1/d^2 := by
    apply add_le_add
    · field_simp; nlinarith only [sq_nonneg (d-b)]
    · field_simp; nlinarith only [mul_nonneg (sq_nonneg (d-b)) (show 0 ≤ 2*d+b by linarith)]
  calc _ = (exp (-u)*t/2) * ((1/(y/2) - (log t-y/2)/(y/2)^2) + (1/(y/2)^2 - 2*(log t-y/2)/(y/2)^3)) := by
         rw [hlog]
         change sqrt X / y^2 * (exp (-u) * u^s * (y+2-(2+8/y)*s*log u)) = (exp (-u)*(sqrt X*u^s)/2) * _
         have hy' : 0 < y := hy
         field_simp; ring
       _ ≤ (exp (-u)*t/2)*(1/log t + 1/(log t)^2) := mul_le_mul_of_nonneg_left
         (hcomp (show 0 < y/2 by dsimp [y]; positivity) (log_pos ht)) (by positivity)
       _ = _ := by change _ = exp (-u)*(t/log t + t/(log t)^2)/2; ring

/-- An ordinary-prime lower bound on the integration window, with arbitrary nonnegative
scale factor. The conclusion is about the actual odd-prime square sum. -/
theorem scaled_squares_of_window {a X k : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) (hk : 0 ≤ k)
    (hcount : ∀ t ∈ Icc (exp (15*log X/32)) (exp (17*log X/32)), k*dusartMinorant t ≤ primeCount t) :
    k*(sqrt X/(log X)^2)*((log X + 2)*squareMean a - 0.003) - 1/2 ≤ oddPrimeSquares a X/2 := by
  let y := log X
  let L := exp (-(a*y)/16)
  let U := exp (a*y/16)
  let c := sqrt X / y^2
  let f := squareTangent (1/(2*a)) y
  have ha0 : 0 < a := by linarith
  have hXp : 0 < X := (by norm_num : (0:ℝ)<10^6).trans_le hX
  have hX1 : 1 < X := (by norm_num : (1:ℝ)<10^6).trans_le hX
  have hc : 0 ≤ c := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  have hy : log ((10:ℝ)^6) ≤ y := log_le_log (by norm_num) hX
  have hlpos : 0 < L := exp_pos _
  have hf : IntegrableOn f (Icc L U) := by
    apply ContinuousOn.integrableOn_Icc
    intro u hu
    have hupos := hlpos.trans_le hu.1
    have hu' := hupos.ne'
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun v : ℝ => exp (-v) * v^(1/(2*a)) * (y+2 - (2+8/y)*(1/(2*a))*log v)) u
    fun_prop (disch := positivity)
  obtain ⟨hi,hb⟩ := primeCount_square_window (L:=L) (U:=U) (by linarith : 1 ≤ a) hXp hlpos.le
  have hcmp : (∫ u in Icc L U, (k*c)*f u) ≤
      ∫ u in Icc L U, (1/2:ℝ)*(exp (-u)*primeCount (squareArgument a X u)) := by
    apply setIntegral_mono_on (hf.const_mul _) (hi.const_mul _) measurableSet_Icc
    intro u hu
    let t := squareArgument a X u
    have hw := squareArgument_window ha0 hXp hu
    have ht : 1 < t := (by norm_num : (1:ℝ)<599).trans ((LargeScaleArithmetic.square_cutoff_gt_599 hy).trans_le hw.1)
    calc (k*c)*f u = k*(c*f u) := mul_assoc ..
         _ ≤ k*(exp (-u)*dusartMinorant t/2) := mul_le_mul_of_nonneg_left
              (tangent_at_prime_argument hX1 (hlpos.trans_le hu.1) ht) hk
         _ = (exp (-u)/2)*(k*dusartMinorant t) := by ring
         _ ≤ (exp (-u)/2)*primeCount t := mul_le_mul_of_nonneg_left (hcount t hw) (by positivity)
         _ = _ := by ring
  rw [integral_const_mul,integral_const_mul] at hcmp
  have hmain := mul_le_mul_of_nonneg_left (square_tangent_window ha hy).le (mul_nonneg hk hc)
  change (k*c)*((y+2)*squareMean a-0.003) ≤ (k*c)*∫ u in Icc L U, f u at hmain
  change (k*c)*((y+2)*squareMean a-0.003) - 1/2 ≤ oddPrimeSquares a X/2
  linarith only [hmain,hcmp,hb]

/-- The concrete bound for all large scales, with no Riemann hypothesis. -/
theorem reduced_squares {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    0.84*(sqrt X/(log X)^2)*((log X+2)*squareMean a-0.003) - 1/2 ≤ oddPrimeSquares a X / 2 := by
  apply scaled_squares_of_window ha hX (by norm_num)
  intro t ht
  exact reduced_count ((LargeScaleArithmetic.square_cutoff_gt_599 (log_le_log (by norm_num) hX)).le.trans ht.1)

end Fujii.TenProgress
