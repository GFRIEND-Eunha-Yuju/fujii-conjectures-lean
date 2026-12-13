import Fujii.LogWeightedInversion
import Fujii.CubeBounds
import Mathlib.Analysis.PSeries

/-! The `u > 2` contribution to Lemma 2.1, on the actual starting Mellin line.
The half-integer telescoping majorant gives `25 / 63` for the absolute tail. -/
noncomputable section
open MeasureTheory Set Filter
namespace Fujii.EffectiveMangoldt
open CubeBounds

/-- The starting line at Mellin order one, in the source variables `y = log X`, `u`. -/
abbrev startingLine (a y u : ℝ) : ℂ := VerticalIntegral' (shiftedIntegrand a 1 u y) 2

private lemma char_eq_real (n : ℕ) : ((chi4 (n : ZMod 4)).re : ℂ) = chi4 (n : ZMod 4) := by
  simp [chi4]

private lemma damped_small (a y u : ℝ) {n : ℕ} (hn : n ≤ 2) : dampedMangoldtTerm a 1 y n u = 0 := by
  interval_cases n <;> norm_num [dampedMangoldtTerm, signedMangoldt, chi4,
    ArithmeticFunction.vonMangoldt_apply_one, ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₄]

private lemma factor (a y u : ℝ) (n : ℕ) : dampedMangoldtTerm a 1 y n u =
    (Real.exp (-Real.log n * u) : ℂ) * dampedMangoldtTerm a 1 y n 0 := by
  simp only [dampedMangoldtTerm, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]; ring

private lemma exp_slice {a : ℝ} (ha : 0 < a) (y : ℝ) {n : ℕ} (hn : 0 < n) :
    inverseKernel a 1 (n / Real.exp y) = (expWeight a (Real.exp y) n : ℂ) :=
  mellinInv_symbol_one ha one_pos (div_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _))

private lemma logWeighted_exp {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) :
    logWeightedTerm a 1 y n = (mangoldtTerm a (Real.exp y) n : ℂ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [logWeightedTerm, signedMangoldt, mangoldtTerm]
  rw [logWeightedTerm, signedMangoldt, exp_slice ha y hn, mangoldtTerm]
  push_cast
  rw [char_eq_real]

private lemma abs_mangoldt_le_one {a X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 < n) :
    |mangoldtTerm a X n| ≤ 1 := by
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))
  have hc : |(chi4 (n : ZMod 4)).re| ≤ 1 := by
    change |(((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ)).re| ≤ 1
    rw [Complex.intCast_re, ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
  have hw : expWeight a X n ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hX.le) _))
  rw [mangoldtTerm, abs_mul, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_pos hl, abs_of_pos (expWeight_pos ..)]
  exact (mul_le_of_le_one_left (expWeight_pos ..).le ((div_le_one₀ hl).mpr
    ((mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hc).trans
      ArithmeticFunction.vonMangoldt_le_log))).trans hw

/-- Absolute integrability on the translation half-line. The integer series at zero
supplies a common majorant times `2^(-u)`. -/
theorem integrableOn_startingLine {a : ℝ} (ha : 0 < a) (y : ℝ) :
    IntegrableOn (startingLine a y) (Ioi 0) := by
  let mass := ∑' n, ‖dampedMangoldtTerm a 1 y n 0‖
  have hc := (dampedMangoldt_hasSum ha one_pos (le_refl 0) y).summable.norm
  have hm : Measurable (fun u ↦ ∑' n, dampedMangoldtTerm a 1 y n u) :=
    .tsum (fun n ↦ by unfold dampedMangoldtTerm; fun_prop)
  have he : (fun u ↦ ∑' n, dampedMangoldtTerm a 1 y n u) =ᵐ[volume.restrict (Ioi 0)] startingLine a y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    exact (dampedMangoldt_hasSum ha one_pos hu.le y).tsum_eq
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Real.log_pos (by norm_num : (1:ℝ)<2))) 0).mul_const mass).mono'
    (hm.aestronglyMeasurable.congr he)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  have hs := dampedMangoldt_hasSum ha one_pos hu.le y
  rw [startingLine, ← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  dsimp only [mass]
  rw [← tsum_mul_left]
  apply hs.summable.norm.tsum_le_tsum _ (hc.mul_left _)
  intro n
  by_cases hn : n ≤ 2
  · simp only [damped_small _ _ _ hn, norm_zero, mul_zero, le_refl]
  rw [factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ n by omega)))) hu.le)

private lemma square_series (k : ℕ) : Summable (fun j : ℕ ↦ 1 / ((j + k : ℕ) : ℝ)^2) :=
  (summable_nat_add_iff k).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))

/-- The numerical majorant including every integer starting at three. For `n ≥ 4`
telescope `1/(n-1/2) - 1/(n+1/2)` and keep the first term exactly. -/
theorem sum_inv_sq_from_three_le : (∑' j : ℕ, 1 / ((j+3 : ℕ) : ℝ)^2) ≤ 25/63 := by
  have partialBound (N : ℕ) : ∑ j ∈ Finset.range N, 1 / ((j+4 : ℕ) : ℝ)^2 ≤
      2 / 7 - 1 / ((N : ℝ) + 7/2) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      apply (add_le_add ih (le_refl _)).trans
      push_cast
      have hn := Nat.cast_nonneg (α := ℝ) N
      field_simp; nlinarith
  have tail : (∑' j : ℕ, 1 / ((j+4 : ℕ) : ℝ)^2) ≤ 2/7 :=
    le_of_tendsto (square_series 4).hasSum.tendsto_sum_nat (.of_forall fun N ↦
      (partialBound N).trans (sub_le_self _ (by positivity)))
  rw [← (square_series 3).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  change 1 / (3:ℝ)^2 + (∑' j : ℕ, 1 / ((j+4 : ℕ) : ℝ)^2) ≤ 25/63
  linarith

private lemma damping_at_two {n : ℕ} (hn : 0 < n) : Real.exp (-Real.log n * 2) = 1 / (n : ℝ)^2 := by
  rw [show -Real.log n * 2 = -(2 * Real.log n) by ring, Real.exp_neg,
    two_mul, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hn), pow_two, one_div]

private lemma integrable_term (a y : ℝ) (n : ℕ) : IntegrableOn (dampedMangoldtTerm a 1 y n) (Ioi 2) := by
  by_cases hn : n ≤ 2
  · rw [show dampedMangoldtTerm a 1 y n = 0 from funext fun _ ↦ damped_small _ _ _ hn]
    exact integrable_zero _ _ _
  have hl := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
  rw [show dampedMangoldtTerm a 1 y n = _ from funext fun u ↦ factor a y u n]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 2).ofReal.mul_const _

private lemma term_integrals {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) :
    (∫ u in Ioi (2:ℝ), dampedMangoldtTerm a 1 y n u) =
        ((mangoldtTerm a (Real.exp y) n / (n:ℝ)^2 : ℝ) : ℂ) ∧
    (∫ u in Ioi (2:ℝ), ‖dampedMangoldtTerm a 1 y n u‖) = |mangoldtTerm a (Real.exp y) n| / (n:ℝ)^2 := by
  by_cases hn : n ≤ 2
  · simp_rw [damped_small _ _ _ hn]
    interval_cases n <;> norm_num [mangoldtTerm, chi4, ArithmeticFunction.vonMangoldt_apply_one, ZMod.χ₄]
  have hl := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
  have hd : dampedMangoldtTerm a 1 y n 0 =
      ((mangoldtTerm a (Real.exp y) n * Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← logWeighted_exp ha]
    simp only [dampedMangoldtTerm, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, logWeightedTerm]
    conv_lhs => rw [← div_mul_cancel₀ (signedMangoldt n) (Complex.ofReal_ne_zero.mpr hl.ne')]
    ring
  have hf : dampedMangoldtTerm a 1 y n = fun u ↦ (Real.exp (-Real.log n * u) : ℂ) *
      ((mangoldtTerm a (Real.exp y) n * Real.log n : ℝ) : ℂ) :=
    funext fun u ↦ (factor a y u n).trans (congrArg _ hd)
  rw [hf]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos hl]
  rw [integral_mul_const, integral_complex_ofReal, integral_mul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hl), neg_div_neg_eq, damping_at_two (by omega)]
  constructor
  · rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  · field_simp

private lemma norm_majorant {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Summable (fun n ↦ ∫ u in Ioi (2:ℝ), ‖dampedMangoldtTerm a 1 y n u‖) := by
  apply (summable_nat_add_iff 3).mp
  apply (square_series 3).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro j
  rw [(term_integrals ha y _).2]
  exact div_le_div_of_nonneg_right (abs_mangoldt_le_one (a := a) (Real.exp_pos y) (by omega : 1 < j+3)) (sq_nonneg _)

/-- Exact, absolutely convergent evaluation of the discarded tail on the starting line. -/
theorem tail_hasSum {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasSum (fun n : ℕ ↦ ((mangoldtTerm a (Real.exp y) n / (n:ℝ)^2 : ℝ) : ℂ))
      (∫ u in Ioi (2:ℝ), startingLine a y u) := by
  have h := hasSum_integral_of_summable_integral_norm (integrable_term a y) (norm_majorant ha y)
  rw [setIntegral_congr_fun (f := fun u ↦ ∑' n, dampedMangoldtTerm a 1 y n u) measurableSet_Ioi
    (fun u hu ↦ (dampedMangoldt_hasSum ha one_pos (by linarith [show 2 < u from hu]) y).tsum_eq)] at h
  simpa only [(term_integrals ha y _).1] using h

/-- Absolute bound for the integral itself, uniformly in `a > 0` and `y ∈ ℝ`. -/
theorem startingLine_tail_norm_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ‖∫ u in Ioi (2:ℝ), startingLine a y u‖ ≤ 25/63 := by
  let f (n : ℕ) : ℂ := ((mangoldtTerm a (Real.exp y) n / (n:ℝ)^2 : ℝ) : ℂ)
  have hs : HasSum f _ := tail_hasSum ha y
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 3]
  have hzero : ∑ n ∈ Finset.range 3, f n = 0 := by
    norm_num [Finset.sum_range_succ, f, mangoldtTerm, chi4, ArithmeticFunction.vonMangoldt_apply_one, ZMod.χ₄]
  rw [hzero, zero_add]
  have hs' := ((summable_nat_add_iff 3).mpr hs.summable).norm
  apply (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum _ (square_series 3)).trans sum_inv_sq_from_three_le)
  intro j
  simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((j+3 : ℕ) : ℝ))]
  exact div_le_div_of_nonneg_right (abs_mangoldt_le_one (a := a) (Real.exp_pos y) (by omega : 1 < j+3)) (sq_nonneg _)

/-- The logarithmically divided sum of Lemma 2.1 is the integral over `[0,2]` plus a
remainder of modulus at most `25 / 63 < 0.4`. -/
theorem mangoldt_sub_startingLine_norm_le {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    ‖((∑' n, mangoldtTerm a X n : ℝ) : ℂ) - ∫ u in (0:ℝ)..2, startingLine a (Real.log X) u‖ ≤ 25/63 := by
  have h := (logWeighted_hasSum ha one_pos (Real.log X)).tsum_eq
  simp_rw [logWeighted_exp ha, Real.exp_log hX] at h
  rw [Complex.ofReal_tsum, h, ← intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_startingLine ha (Real.log X)) (by norm_num : (0:ℝ) ≤ 2), sub_sub_cancel]
  exact startingLine_tail_norm_le ha _

end Fujii.EffectiveMangoldt
