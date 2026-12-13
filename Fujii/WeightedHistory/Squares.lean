import Fujii.WeightedHistory.PrimePowers
import Fujii.WeightedHistory.Wave
import Fujii.PrimeSquareAbel

/-! A lower bound for the *undivided* log-weighted prime-square term. On the
window `exp(y/4) < p ≤ exp(3*y/4)` every retained prime has `log p ≥ y/4`.
The Abel estimate is used for that window's mass, not as an estimate for a
series in which the von Mangoldt coefficient has been divided by `log n`. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace Fujii.WeightedHistory
open PrimeSquareAbel
open private exponential_tails scaledWeight tailSeries sq_exp_half from Fujii.PrimeSquareAbel

private lemma sq_nonneg (y : ℝ) (n : ℕ) : 0 ≤ Real.log n * sqTerm y n := by
  unfold sqTerm; split_ifs with h
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le))
      (integerKernel_pos 1 (div_pos (pow_pos (Nat.cast_pos.mpr h.1.pos) 2) (Real.exp_pos y))).le
  · simp

lemma squares_summable (y : ℝ) : Summable (fun n : ℕ ↦ Real.log n * sqTerm y n) := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : -(3:ℝ) < -1)).mul_left (2*Real.exp y^2)
  apply hs.of_nonneg_of_le (sq_nonneg y)
  intro n; unfold sqTerm; split_ifs with h
  · have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.1.pos
    have hx := div_pos (pow_pos hn 2) (Real.exp_pos y)
    have hk := (le_abs_self _).trans (integerKernel_le_quadratic 1 hx)
    calc
      _ ≤ (n:ℝ) * (2 / ((n:ℝ)^2 / Real.exp y)^2) := mul_le_mul (Real.log_le_self hn.le) hk (integerKernel_pos 1 hx).le hn.le
      _ = _ := by rw [Real.rpow_neg hn.le, Real.rpow_ofNat]; field_simp
  · simp only [mul_zero]; positivity

private lemma normalized_limit : Tendsto (fun y ↦ (normalizedOddPrimeSquares 1 2 y).re) atTop (𝓝 (center/2)) := by
  have h := (oddPrimeSquares_secondOrder one_pos (by norm_num : (0:ℝ)<2)).trans_tendsto
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  let D := deriv (mellinSymbol 1 2) (1/2)
  let M := mellinSymbol 1 2 (1/2)
  have ht : Tendsto (fun y : ℝ ↦ 1 / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hD : Tendsto (fun y : ℝ ↦ D / (2*(y:ℂ))) atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp ht
    simpa [Function.comp_def,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hc.const_mul (D/2)
  have hM : Tendsto (fun y : ℝ ↦ M/2-D/(2*(y:ℂ))) atTop (𝓝 (M/2)) := by
    simpa using (tendsto_const_nhds (x:=M/2)).sub hD
  have hN : Tendsto (normalizedOddPrimeSquares 1 2) atTop (𝓝 (M/2)) := by
    simpa [M,D] using h.add hM
  simpa [M, center, Function.comp_def] using (Complex.continuous_re.tendsto _).comp hN

private lemma window_lower {y : ℝ} (hl : 2 ≤ Real.exp (y/4)) :
    (y/4) * (primeWindowSum (scaledWeight 1 2 (Real.exp (y/2))) (Real.exp (y/4)) (Real.exp (3*y/4))).re ≤ squares y := by
  let W := Finset.Ioc ⌊Real.exp (y/4)⌋₊ ⌊Real.exp (3*y/4)⌋₊
  change (y/4) * (∑ n ∈ W, if n.Prime then scaledWeight 1 2 (Real.exp (y/2)) n else 0).re ≤ _
  rw [Complex.re_sum, Finset.mul_sum]
  refine (Finset.sum_le_sum (g:=fun n : ℕ ↦ Real.log n * sqTerm y n) ?_).trans
    ((squares_summable y).sum_le_tsum W (fun n _ ↦ sq_nonneg y n))
  intro n hn
  have hn₀ := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hn).1
  have hn₂ : 2 < n := by exact_mod_cast hl.trans_lt hn₀
  by_cases hp : n.Prime
  · have hx : 0 < (n:ℝ)^2 / Real.exp y := div_pos (pow_pos (Nat.cast_pos.mpr hp.pos) 2) (Real.exp_pos y)
    simp only [hp,ite_true,sqTerm,hn₂,and_self,scaledWeight,div_pow,sq_exp_half,kernel_two hx,ofReal_re]
    exact mul_le_mul_of_nonneg_right ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).2 hn₀).le
      (integerKernel_pos 1 hx).le
  · simp [hp,sqTerm]

/-- The positive square term retains at least an eighth of the central Mellin value,
on the natural `exp(y/2)` scale. No Riemann hypothesis is used. -/
theorem squares_lower : ∀ᶠ y : ℝ in atTop, (center/8)*Real.exp (y/2) ≤ squares y := by
  let C := lineMass 1 2 (1/8) + lineMass 1 2 2 * tailSeries
  have hsmall : Tendsto (fun y : ℝ ↦ (y/2)*C*Real.exp (-y/8)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_div_const (by norm_num : 0<(8:ℝ)))
    convert h.const_mul (4*C) using 1
    · ext y; simp only [Function.comp_apply,id_eq,pow_one,neg_div]; ring
    · simp
  have hE := (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : 0<(4:ℝ)))).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop (0:ℝ),hE,
    normalized_limit.eventually_const_lt (show 3*center/8 < center/2 by linarith only [center_pos]),
    hsmall.eventually_lt_const (show 0 < center/8 by linarith only [center_pos])] with y hy hl hN hsmall
  let E := Real.exp (y/2)
  let F := (oddPrimeSquareSum (inverseKernel 1 2) (Real.exp y)).re
  let W := (primeWindowSum (scaledWeight 1 2 E) (Real.exp (y/4)) (Real.exp (3*y/4))).re
  have hE : 0 < E := Real.exp_pos _
  have hF : 3*center/8 < y/(2*E) * F := by
    simpa only [normalizedOddPrimeSquares, Complex.real_smul, smul_eq_mul, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, E, F] using hN
  have ht := exponential_tails (a:=1) (r:=2) one_pos (by norm_num) hl hy
  have hdiff : F-W ≤ C*E*Real.exp (-y/8) := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ht)
  have hFl : 3*center/8*(2*E) < y*F := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hF; exact hF
  have htail := mul_lt_mul_of_pos_right hsmall hE
  have hdiff' := mul_le_mul_of_nonneg_left hdiff hy.le
  have hW : y/4 * W ≤ squares y := window_lower hl
  linarith only [hFl, htail, hdiff',hW]

end Fujii.WeightedHistory
