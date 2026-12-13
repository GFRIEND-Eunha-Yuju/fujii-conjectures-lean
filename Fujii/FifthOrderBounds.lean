import Fujii.FifthOrderCorrection
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Rational enclosures of the jump correction at the three contributing small primes. -/
noncomputable section
open Set MeasureTheory Filter
namespace Fujii.FifthOrder

private lemma exp_fraction (y : ℝ) : Real.exp ((7/64)*y) ≤ 57/64 + (7/64)*Real.exp y := by
  have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ y) (by norm_num : (0:ℝ)≤57/64)
    (by norm_num : (0:ℝ)≤7/64) (by norm_num : (57/64:ℝ)+7/64=1)
  simpa [smul_eq_mul] using h

private lemma jump_three_fourths {x : ℝ} (hx : 3/4 < x) :
    jumpSeries (Real.log x-Real.log (3/4)) ≤ (7/32)*(1+7/192)*(57/64+(7/64)*x) := by
  have ht : (0:ℝ)<3/4 := by norm_num
  have hx0 := ht.trans hx
  have hu := sub_pos.mpr (Real.log_lt_log ht hx)
  have hA := exp_fraction (-Real.log (3/4))
  rw [Real.exp_neg, Real.exp_log ht] at hA
  have hB := exp_fraction (Real.log x)
  rw [Real.exp_log hx0] at hB
  have he : Real.exp ((7/64)*(Real.log x-Real.log (3/4))) =
      Real.exp ((7/64)*(-Real.log (3/4))) * Real.exp ((7/64)*Real.log x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ (7/32) * Real.exp ((7/64)*(Real.log x-Real.log (3/4))) := (jumpSeries_bounds hu).2
       _ ≤ _ := by
         rw [he, mul_assoc (7/32:ℝ)]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
         exact mul_le_mul (hA.trans_eq (by norm_num)) hB (Real.exp_pos _).le (by norm_num)

/-- Upper correction at the prime three. -/
theorem correction_three_lt : correction (3/4) < 131/1000 := by
  let A : ℝ := (7/32)*(1+7/192)*(57/64)
  let B : ℝ := (7/32)*(1+7/192)*(7/64)
  let phase := fun x : ℝ => Real.exp (-(x^5/5))
  have h1 : IntegrableOn (fun x : ℝ => A*(x^1*phase x)) (Ioi (3/4)) :=
    (moment_integrable 1 (by decide) (by norm_num)).const_mul A
  have h2 : IntegrableOn (fun x : ℝ => B*(x^2*phase x)) (Ioi (3/4)) :=
    (moment_integrable 2 (by decide) (by norm_num)).const_mul B
  have hb (x : ℝ) (hx : x ∈ Ioi (3/4:ℝ)) : correctionDensity (3/4) x ≤ A*(x^1*phase x) + B*(x^2*phase x) := calc
    _ ≤ (x*phase x) * ((7/32)*(1+7/192)*(57/64+(7/64)*x)) :=
        mul_le_mul_of_nonneg_left (jump_three_fourths hx) (mul_nonneg ((by norm_num : (0:ℝ)<3/4).trans hx).le (Real.exp_pos _).le)
    _ = _ := by dsimp only [A,B]; ring
  rw [correction_change (by norm_num : (0:ℝ)<3/4)]
  calc _ ≤ ∫ x in Ioi (3/4:ℝ), A*(x^1*phase x) + B*(x^2*phase x) :=
           setIntegral_mono_on (integrable_correctionDensity (by norm_num)) (h1.add h2) measurableSet_Ioi hb
       _ = A*(∫ x in Ioi (3/4:ℝ), x^1*phase x) + B*(∫ x in Ioi (3/4:ℝ), x^2*phase x) := by
           rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
       _ < A*(569/1000) + B*(647/1000) :=
           add_lt_add (mul_lt_mul_of_pos_left first_moment_lt (by norm_num [A]))
             (mul_lt_mul_of_pos_left second_moment_lt (by norm_num [B]))
       _ < _ := by norm_num [A,B]

/-- Upper correction at the prime seven. -/
theorem correction_seven_lt : correction (7/4) < 16/10000 :=
  (correction_le (by norm_num : (0:ℝ)<7/4)).trans_lt <|
    (mul_lt_mul_of_pos_left exp_seven_fourths_lt (by norm_num : (0:ℝ)<(7/32)/(7/4)^3)).trans (by norm_num)

/-- The first jump alone on the segment from `5/4` to `7/4` yields the lower bound. -/
theorem correction_five_gt : 34/1000 < correction (5/4) := by
  let a : ℝ := 5/4
  let b : ℝ := 7/4
  have ha : 0 < a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a,b]
  have hlog : Real.log b - Real.log a ≤ 1/2 := by
    rw [← Real.log_div (by norm_num [b]) ha.ne']; apply le_of_lt
    apply (Real.log_lt_iff_lt_exp (by norm_num [a,b])).mpr
    exact (by norm_num [a,b] : b/a < 1/2+1).trans_le (Real.add_one_le_exp _)
  let F := fun x : ℝ => x * Real.exp (-(x^5/5))
  have hF : IntegrableOn F (Ioc a b) :=
    (by dsimp only [F]; fun_prop : Continuous F).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpos : ∀ᵐ x ∂volume.restrict (Ioi a), 0 ≤ correctionDensity a x := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx using correctionDensity_nonneg ha hx
  have hbound (x : ℝ) (hx : x ∈ Ioc a b) : (1/5)*F x ≤ correctionDensity a x := by
    have hu := sub_pos.mpr (Real.log_lt_log ha hx.1)
    have hv : Real.log x - Real.log a ≤ 1/2 :=
      (sub_le_sub_right (Real.log_le_log (ha.trans hx.1) hx.2) _).trans hlog
    rw [mul_comm (1/5:ℝ)]; exact mul_le_mul_of_nonneg_left (((jump_bounds hu).2.2 hv).trans (jumpSeries_bounds hu).1)
      (mul_nonneg (ha.trans hx.1).le (Real.exp_pos _).le)
  rw [correction_change ha]
  calc (34/1000:ℝ) = (1/5)*(17/100) := by norm_num
       _ < (1/5)*(∫ x in a..b, F x) := mul_lt_mul_of_pos_left first_moment_segment_gt (by norm_num)
       _ = ∫ x in Ioc a b, (1/5)*F x := by rw [intervalIntegral.integral_of_le hab, integral_const_mul]
       _ ≤ ∫ x in Ioc a b, correctionDensity a x :=
           setIntegral_mono_on (hF.const_mul _) ((integrable_correctionDensity ha).mono_set (fun _ h => h.1)) measurableSet_Ioc hbound
       _ ≤ ∫ x in Ioi a, correctionDensity a x :=
           integral_mono_measure (volume.restrict_mono_set (fun _ (h : _ ∈ Ioc a b) => h.1)) hpos (integrable_correctionDensity ha)

end Fujii.FifthOrder
