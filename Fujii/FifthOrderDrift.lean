import Fujii.FifthOrderDensity

/-! Mass and first moment of the jump density tilted to the line `re s = 3`. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Fujii.FifthOrder

def tilted (u : ℝ) := Real.exp (-3*u) * jump u
def mass := ∫ u in Ioi (0:ℝ), tilted u
def scale : ℝ := (2:ℝ)^(1/5:ℝ) * Real.exp (-mass)

lemma integrable_tilted : IntegrableOn tilted (Ioi 0) := int_decay_jump (by norm_num)

lemma mass_le : mass ≤ 7/96 := by
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ)<0) 0).mul_const (7/32:ℝ)
  calc mass ≤ ∫ u in Ioi (0:ℝ), Real.exp (-3*u) * (7/32:ℝ) := by
         apply integral_mono_ae integrable_tilted hi
         filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
         exact mul_le_mul_of_nonneg_left (jump_bounds hu).2.1 (Real.exp_pos _).le
       _ = _ := by rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num)]; norm_num

lemma scale_gt : 21/20 < scale := by
  have hp : (8/7:ℝ) < (2:ℝ)^(1/5:ℝ) := by
    apply lt_of_not_ge; intro h
    have H := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) h 5
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at H
    norm_num at H
  have he : 89/96 ≤ Real.exp (-mass) := by linarith [mass_le, Real.add_one_le_exp (-mass)]
  exact (show (21/20:ℝ) < (8/7)*(89/96) by norm_num).trans_le (mul_le_mul hp.le he (by norm_num) (Real.rpow_nonneg (by norm_num) _))

private def poly (w : ℝ) := 1+w+w^2+w^3+w^4
private def primitive (w : ℝ) := (w+w^2/2-Real.log (poly w))/5

private lemma poly_pos {w : ℝ} (hw : 0 ≤ w) : 0 < poly w := by unfold poly; positivity

private lemma primitive_deriv {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt primitive ((1+w - (1+2*w+3*w^2+4*w^3)/poly w)/5) w := by
  have hp : HasDerivAt poly (1+2*w+3*w^2+4*w^3) w := by
    convert (((((hasDerivAt_id w).const_add 1).add (hasDerivAt_pow 2 w)).add (hasDerivAt_pow 3 w)).add (hasDerivAt_pow 4 w)) using 1
    · rfl
    · norm_num
  convert (((hasDerivAt_id w).add ((hasDerivAt_pow 2 w).div_const 2)).sub (hp.log (poly_pos hw).ne')).div_const 5 using 1
  · rfl
  · norm_num

private def antideriv (u : ℝ) := primitive (Real.exp (-u))

private lemma antideriv_deriv (u : ℝ) (hu : 0 < u) : HasDerivAt antideriv (u*tilted u) u := by
  let w := Real.exp (-u)
  have hw : 0 < w := Real.exp_pos _
  have hw' : w < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (primitive_deriv hw.le).comp u (hasDerivAt_id u).neg.exp
  apply h.congr_deriv
  change ((1+w-(1+2*w+3*w^2+4*w^3)/poly w)/5)*(w*(-1)) = u*tilted u
  have powe (n : ℕ) : Real.exp (-(n:ℝ)*u) = w^n := by rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  rw [tilted, jump, show Real.exp (-3*u) = w^3 from powe 3, show Real.exp (-2*u) = w^2 from powe 2, show Real.exp (-5*u) = w^5 from powe 5]
  rw [show Real.exp (-u) = w by rfl]
  have hw5 := pow_lt_one₀ hw.le hw' (by decide : 5 ≠ 0)
  field_simp [hu.ne', (poly_pos hw.le).ne', (show 1-w ≠ 0 by linarith), (show 1-w^5 ≠ 0 by linarith)]
  dsimp [poly]; ring

private lemma antideriv_limit : Tendsto antideriv atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hp : Tendsto primitive (𝓝 0) (𝓝 (primitive 0)) := (primitive_deriv (w:=0) le_rfl).continuousAt.tendsto
  have h0 : primitive 0 = 0 := by norm_num [primitive, poly]
  rw [h0] at hp
  exact hp.comp h

private lemma antideriv_continuous_zero : ContinuousAt antideriv 0 := by
  change ContinuousAt (primitive ∘ (fun u : ℝ => Real.exp (-u))) (0:ℝ)
  apply ContinuousAt.comp (f := fun u : ℝ => Real.exp (-u))
  · exact (primitive_deriv (Real.exp_pos _).le).continuousAt
  · exact (Real.continuous_exp.comp continuous_neg).continuousAt

/-- The exact first moment cancels the linear phase of the normalized Gamma quotient. -/
theorem first_tilted_moment :
    IntegrableOn (fun u => u*tilted u) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), u*tilted u) = (Real.log 5 - 3/2)/5 := by
  have hp (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : 0 ≤ u*tilted u :=
    mul_nonneg hu.le (mul_nonneg (Real.exp_pos _).le (jump_bounds hu).1.le)
  have hc := antideriv_continuous_zero.continuousWithinAt (s:=Ici 0)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg (g:=antideriv) (g':=fun u => u*tilted u) hc antideriv_deriv hp antideriv_limit, ?_⟩
  calc _ = 0 - antideriv 0 := integral_Ioi_of_hasDerivAt_of_nonneg (g:=antideriv) (g':=fun u => u*tilted u) hc antideriv_deriv hp antideriv_limit
       _ = _ := by norm_num [antideriv, primitive, poly] <;> ring

end Fujii.FifthOrder
