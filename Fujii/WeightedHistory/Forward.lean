import Fujii.WeightedHistory.Squares
import Fujii.WeightedHistory.Remainders

/-! The weighted historical implication, on the original multiplicative scale. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace Fujii.WeightedHistory

private lemma below_central (C b : ℝ) (hb : b < 1/2) : ∀ᶠ y : ℝ in atTop,
    C * Real.exp (b*y) ≤ center/100 * Real.exp (y/2) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hb))
  have ht : Tendsto (fun y : ℝ ↦ C*Real.exp (-((1/2-b)*y))) atTop (𝓝 0) := by
    simpa using h.const_mul C
  filter_upwards [ht.eventually_lt_const (show 0 < center/100 by linarith only [center_pos])] with y hy
  have he : Real.exp (-((1/2-b)*y))*Real.exp (y/2) = Real.exp (b*y) := by
    rw [←Real.exp_add]; congr 1; ring
  exact (mul_le_mul_of_nonneg_right hy.le (Real.exp_pos (y/2)).le).trans_eq' (by rw [mul_assoc,he])

/-- Under RH4 the log-weighted observable is eventually bounded above by a strictly
negative multiple of `exp(y/2)`. This quantitative bound concerns only `k=2`. -/
theorem weighted_eventual_upper (hRH : RH4) : ∀ᶠ y : ℝ in atTop,
    weightedSum (Real.exp (-y)) ≤ -(center/20 * Real.exp (y/2)) := by
  obtain ⟨A,_,hA⟩ := left_bound hRH
  obtain ⟨B,_,hB⟩ := higher_bound
  filter_upwards [squares_lower,below_central A (1/4) (by norm_num),below_central B (2/5) (by norm_num)] with y hs ha hb
  let E := Real.exp (y/2)
  let J := VerticalIntegral' (shiftedIntegrand 1 2 0 y) (1/4)
  let W := zeroWave 1 2 (1/2) y
  have hj : J.re ≤ center/100*E := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((hA y).trans ha))
  have hh : -(higher y).re ≤ center/100*E := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((hB y).trans hb))
  have hw : E * -W.re ≤ E * (center*(83/2000)) := mul_le_mul_of_nonneg_left (wave_bound hRH y) (Real.exp_pos _).le
  have he : weightedSum (Real.exp (-y)) = J.re-E*W.re-squares y-(higher y).re := by
    simpa only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] using
      congrArg Complex.re (weighted_explicit hRH y)
  change center/8*E ≤ squares y at hs
  change weightedSum (Real.exp (-y)) ≤ -(center/20*E)
  have hp := mul_pos center_pos (show 0 < E from Real.exp_pos _)
  linarith only [he,hj,hh,hw,hs,hp]

/-- The forward implication in the exact original prime variable, with `log p`. -/
theorem printed_weighted_limit_of_RH4 (hRH : RH4) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, if n.Prime ∧ 2 < n then
      ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * Real.log n * integerKernel 2 (x*n)
      else 0) (𝓝[>] (0 : ℝ)) atBot := by
  have hE := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : 0<(2:ℝ)))
  have ht : Tendsto (fun y : ℝ ↦ weightedSum (Real.exp (-y))) atTop atBot :=
    tendsto_atBot_mono' atTop (weighted_eventual_upper hRH)
      (tendsto_neg_atTop_atBot.comp (hE.const_mul_atTop (by linarith only [center_pos] : 0 < center/20)))
  have hlog := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simp only [← weightedSum_eq_printed]
  apply (ht.comp hlog).congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with x hx
  simp only [Function.comp_apply,neg_neg, Real.exp_log (show 0 < x from hx)]

end Fujii.WeightedHistory
