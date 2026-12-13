import Fujii.BetaZeroMassDerivative
import Fujii.VerticalDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.AbelSummation

/-! # A derivative bound for the height-1127 edge of the beta zero count

Cut the Abel integral at 256, where the partial character sum vanishes. The
finite Dirichlet polynomial contributes at most 256 to the derivative norm.
On the remaining half-line the logarithmic moment is bounded using
`log t ≤ (3/2) * t^(1/4)` and the integral of `t^(-5/4)` from 256 is one.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open LeanLab.PNTPort.DirichletZF (A measurable_A LFunction_eq_integral)

namespace Fujii.SharpnessTopEdge

private def coeff (n : ℕ) : ℂ := chi4 (n : ZMod 4)

private lemma coeff_zero : coeff 0 = 0 := by
  change ((ZMod.χ₄ ((0 : ℕ) : ZMod 4) : ℤ) : ℂ) = 0
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  norm_num

private lemma omit_zero (f : ℕ → ℂ) (hf : f 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.Icc 0 n, f j = ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hf, zero_add,
    ← Finset.Icc_add_one_left_eq_Ioc]
  rfl

private lemma partialSum_norm (t : ℝ) : ‖A chi4 t‖ ≤ 1 := by
  rw [BetaMassCalc.tile_cast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (BetaMassCalc.tile_mem t).1]
  exact (BetaMassCalc.tile_mem t).2

private def abelWeight (s : ℂ) (t : ℝ) := A chi4 t * (t : ℂ) ^ (-(s + 1))

private def abelSlope (s : ℂ) (t : ℝ) := -abelWeight s t * (Real.log t : ℂ)

private def dirichletPrefix (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) 256, (n : ℂ) ^ (-s) * coeff n

private def prefixSlope (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) 256, -((n : ℂ) ^ (-s) * (Real.log n : ℂ)) * coeff n

private lemma abelWeight_meas (s : ℂ) {c : ℝ} (hc : 0 < c) :
    AEStronglyMeasurable (abelWeight s) (volume.restrict (Ioi c)) := by
  have h : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-(s+1))) (Ioi c) := fun t ht ↦
    (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hc.trans ht).ne')).continuousWithinAt
  exact (measurable_A chi4).aestronglyMeasurable.mul (h.aestronglyMeasurable measurableSet_Ioi)

private lemma abelWeight_norm {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖abelWeight s t‖ ≤ t ^ (-(s.re + 1)) := by
  rw [abelWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) (partialSum_norm t)

private lemma abelWeight_int {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (abelWeight s) (Ioi c) := by
  apply (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re+1) < -1) hc).mono'
    (abelWeight_meas s hc)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact abelWeight_norm (hc.trans ht) s

private lemma prefix_eq_integral {s : ℂ} (hs : 0 < s.re) :
    dirichletPrefix s = s * ∫ t in Ioc (1 : ℝ) 256, abelWeight s t := by
  let f (t : ℝ) : ℂ := (t : ℂ) ^ (-s)
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt f (-s * (t : ℂ) ^ (-(s+1))) t := by
    simpa only [f, show -s - 1 = -(s+1) by ring] using
      hasDerivAt_ofReal_cpow_const ht.ne' (neg_ne_zero.mpr hs0)
  have hc : ContinuousOn (fun t : ℝ ↦ -s * (t : ℂ) ^ (-(s+1))) (Icc 1 256) := by
    apply continuousOn_const.mul
    exact fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hi : IntegrableOn (deriv f) (Icc 1 256) :=
    (hc.integrableOn_compact isCompact_Icc).congr_fun
      (fun _ ht ↦ (hd (zero_lt_one.trans_le ht.1)).deriv.symm) measurableSet_Icc
  have hAbel := sum_mul_eq_sub_integral_mul₀' (f := f) coeff coeff_zero 256
    (fun _ ht ↦ (hd (zero_lt_one.trans_le ht.1)).differentiableAt) hi
  have hcut : ∑ k ∈ Finset.Icc 0 256, coeff k = 0 := by
    rw [omit_zero coeff coeff_zero]
    have hA : A chi4 256 = 0 := by
      rw [BetaMassCalc.tile_cast]; norm_num [BetaMassCalc.tile]
    simpa only [A, Nat.floor_ofNat, coeff] using hA
  have hpiece : (∫ t in Ioc (1 : ℝ) 256, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, coeff k) =
      -s * ∫ t in Ioc (1 : ℝ) 256, abelWeight s t := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd (zero_lt_one.trans ht.1)).deriv, omit_zero coeff coeff_zero]
    dsimp only [abelWeight, A, coeff]; ring
  norm_num only [Nat.cast_ofNat] at hAbel
  rw [hcut, mul_zero, zero_sub, hpiece, neg_mul, neg_neg] at hAbel
  rw [omit_zero (fun n ↦ f n * coeff n) (by rw [coeff_zero, mul_zero])] at hAbel
  simpa only [dirichletPrefix, f, Complex.ofReal_natCast, Nat.cast_ofNat] using hAbel

private lemma beta_eq_prefix_tail {s : ℂ} (hs : 0 < s.re) :
    chi4.LFunction s = dirichletPrefix s + s * ∫ t in Ioi (256 : ℝ), abelWeight s t := by
  rw [LFunction_eq_integral chi4_ne_one hs, prefix_eq_integral hs]
  change s * (∫ t in Ioi (1 : ℝ), abelWeight s t) = _
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 256),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi, mul_add]
  · exact (abelWeight_int hs zero_lt_one).mono_set Ioc_subset_Ioi_self
  · exact abelWeight_int hs (by norm_num)

/-- The inequality `log u ≤ u - 1` at the exponential scale gives
`p * log t * exp 1 ≤ t^p`. -/
private lemma log_le_power {t p c : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hc : 1 ≤ c * (p * Real.exp 1)) : Real.log t ≤ c * t ^ p := by
  have h := Real.add_one_le_exp (Real.log t * p - 1)
  rw [Real.exp_sub, ← Real.rpow_def_of_pos ht] at h
  have h' := (le_div_iff₀ (Real.exp_pos 1)).mp
    (show Real.log t * p ≤ t ^ p / Real.exp 1 by linarith only [h])
  apply (mul_le_mul_iff_of_pos_right (mul_pos hp (Real.exp_pos 1))).mp
  nlinarith only [h', mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le p)]

private lemma prefix_hasDeriv (s : ℂ) : HasDerivAt dirichletPrefix (prefixSlope s) s := by
  unfold dirichletPrefix prefixSlope
  apply HasDerivAt.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
  have h := (((hasDerivAt_id s).neg.const_cpow (c := (n : ℂ)) (Or.inl hn0)).mul_const (coeff n))
  simpa only [Pi.neg_apply, id_eq, Complex.natCast_log, mul_neg, mul_one] using h

private lemma prefixSlope_norm {s : ℂ} (hs : 1/2 ≤ s.re) : ‖prefixSlope s‖ ≤ 256 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ n ∈ Finset.Icc (1 : ℕ) 256, ‖-((n : ℂ) ^ (-s) * (Real.log n : ℂ)) * coeff n‖)
        ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) 256, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hp := zero_lt_one.trans_le hn1
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1/2 : ℝ) := by
        simpa only [one_mul] using log_le_power (c := 1) hp (by norm_num : (0 : ℝ) < 1/2)
          (by linarith only [Real.exp_one_gt_d9])
      have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hs)
      rw [norm_mul, norm_neg, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1)]
      calc _ ≤ (n : ℝ)^(-s.re) * Real.log n :=
                 mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.log_nonneg hn1))
                   (chi4.norm_le_one _)
           _ ≤ (n : ℝ)^(-(1/2 : ℝ)) * (n : ℝ)^(1/2 : ℝ) :=
                 mul_le_mul hpow hlog (Real.log_nonneg hn1) (Real.rpow_nonneg hp.le _)
           _ = 1 := by rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
    _ = 256 := by simp [Nat.card_Icc]

private lemma abelSlope_hasDeriv {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun z ↦ abelWeight z t) (abelSlope s t) s := by
  have h := ((((hasDerivAt_id s).add_const 1).neg.const_cpow (c := (t : ℂ))
    (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))).const_mul (A chi4 t))
  convert h using 1
  · rfl
  · simp only [abelSlope, abelWeight, Pi.neg_apply, id_eq, Complex.ofReal_log ht.le]
    ring

private lemma abelSlope_norm {t q p c : ℝ} {s : ℂ} (ht : 1 ≤ t) (hs : q ≤ s.re)
    (hp : 0 < p) (hc : 1 ≤ c * (p * Real.exp 1)) :
    ‖abelSlope s t‖ ≤ c * t ^ (p - (q + 1)) := by
  have ht0 := zero_lt_one.trans_le ht
  have hpow := (abelWeight_norm ht0 s).trans
    (Real.rpow_le_rpow_of_exponent_le ht (by linarith : -(s.re + 1) ≤ -(q + 1)))
  rw [abelSlope, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg ht)]
  calc
    _ ≤ t ^ (-(q+1)) * (c * t ^ p) :=
      mul_le_mul hpow (log_le_power ht0 hp hc) (Real.log_nonneg ht) (Real.rpow_nonneg ht0.le _)
    _ = c * t ^ (p - (q+1)) := by rw [sub_eq_add_neg, Real.rpow_add ht0]; ring

private lemma tail_hasDeriv {s : ℂ} (hs : 1/2 ≤ s.re) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in Ioi (256 : ℝ), abelWeight z t)
      (∫ t in Ioi (256 : ℝ), abelSlope s t) s := by
  have hU : {z : ℂ | 1/4 < z.re} ∈ 𝓝 s :=
    Complex.continuous_re.continuousAt (Ioi_mem_nhds (by linarith : 1/4 < s.re))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := abelWeight) (F' := abelSlope)
    (bound := fun t : ℝ ↦ 8 * t ^ (-(9/8 : ℝ))) hU ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun z ↦ abelWeight_meas z (by norm_num)
  · exact abelWeight_int (by linarith) (by norm_num)
  · exact (abelWeight_meas s (by norm_num : (0 : ℝ) < 256)).neg.mul
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (256 : ℝ)))]
      with t ht z hz
    change 256 < t at ht
    change 1/4 < z.re at hz
    convert abelSlope_norm (by linarith : 1 ≤ t) hz.le (by norm_num : (0 : ℝ) < 1/8)
      (by linarith only [Real.exp_one_gt_d9] : 1 ≤ 8 * ((1/8) * Real.exp 1)) using 1
    norm_num
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : -(9/8 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 256)).const_mul 8
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (256 : ℝ)))]
      with t ht z _
    exact abelSlope_hasDeriv (lt_trans (by norm_num : (0 : ℝ) < 256) ht) z

private lemma tail_norm {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖∫ t in Ioi (256 : ℝ), abelWeight s t‖ ≤ 1/8 := by
  have h : ‖∫ t in Ioi (256 : ℝ), abelWeight s t‖ ≤ ∫ t in Ioi (256 : ℝ), t ^ (-(3/2 : ℝ)) := by
    apply norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (256 : ℝ)))] with t ht
    change 256 < t at ht
    exact (abelWeight_norm (by linarith) s).trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ t) (by linarith))
  refine h.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

private lemma tailSlope_norm {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖∫ t in Ioi (256 : ℝ), abelSlope s t‖ ≤ 3/2 := by
  have h : ‖∫ t in Ioi (256 : ℝ), abelSlope s t‖ ≤
      ∫ t in Ioi (256 : ℝ), (3/2 : ℝ) * t ^ (-(5/4 : ℝ)) := by
    apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt
      (by norm_num : -(5/4 : ℝ) < -1) (by norm_num)).const_mul (3/2))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (256 : ℝ)))] with t ht
    change 256 < t at ht
    convert abelSlope_norm (by linarith : 1 ≤ t) hs (by norm_num : (0 : ℝ) < 1/4)
      (by linarith only [Real.exp_one_gt_d9] : 1 ≤ (3/2) * ((1/4) * Real.exp 1)) using 1
    norm_num
  refine h.trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

/-- A uniform complex derivative bound on the horizontal edge used to count beta zeros. -/
theorem deriv_norm_le {σ : ℝ} (h₁ : 1/2 ≤ σ) (h₂ : σ ≤ 2) :
    ‖deriv chi4.LFunction (vertical σ 1127)‖ ≤ 2048 := by
  let s := vertical σ 1127
  have hs : 1/2 ≤ s.re := by simpa [s] using h₁
  have hsnorm : ‖s‖ ≤ 1129 := by
    calc
      ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖((1127 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ 1129 := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (by linarith : 0 ≤ σ),
                         Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1127)]; linarith
  have hpos : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
    Complex.continuous_re.continuousAt (Ioi_mem_nhds (by linarith : 0 < s.re))
  have heq : chi4.LFunction =ᶠ[𝓝 s] fun z ↦ dirichletPrefix z + z * ∫ t in Ioi (256 : ℝ), abelWeight z t := by
    filter_upwards [hpos] with z hz using beta_eq_prefix_tail hz
  have hd := ((prefix_hasDeriv s).add ((hasDerivAt_id s).mul (tail_hasDeriv hs))).congr_of_eventuallyEq heq
  change ‖deriv chi4.LFunction s‖ ≤ 2048
  rw [hd.deriv]
  simp only [id_eq, one_mul]
  calc
    _ ≤ ‖prefixSlope s‖ + (‖∫ t in Ioi (256 : ℝ), abelWeight s t‖ +
        ‖s * ∫ t in Ioi (256 : ℝ), abelSlope s t‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 256 + (1/8 + 1129 * (3/2 : ℝ)) := by
      rw [norm_mul]
      exact add_le_add (prefixSlope_norm hs) (add_le_add (tail_norm hs)
        (mul_le_mul hsnorm (tailSlope_norm hs) (norm_nonneg _) (by norm_num)))
    _ ≤ 2048 := by norm_num

/-- Horizontal Lipschitz estimate, in either orientation and including the endpoints. -/
theorem horizontal_lipschitz {σ τ : ℝ} (hσ : σ ∈ Icc (1/2 : ℝ) 2) (hτ : τ ∈ Icc (1/2 : ℝ) 2) :
    ‖chi4.LFunction (vertical σ 1127) - chi4.LFunction (vertical τ 1127)‖ ≤ 2048 * |σ - τ| := by
  let f (x : ℝ) := chi4.LFunction (vertical x 1127)
  let d (x : ℝ) := deriv chi4.LFunction (vertical x 1127)
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    have h := (((DirichletCharacter.differentiable_LFunction chi4_ne_one) (vertical x 1127)).hasDerivAt.comp
      (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (((1127 : ℝ) : ℂ) * Complex.I))).comp_ofReal
    simpa only [f, d, vertical, Function.comp_def, id_eq, mul_one] using h
  have h := (convex_Icc (1/2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := d) (C := 2048) (fun x _ ↦ (hd x).hasDerivWithinAt)
    (fun x (hx : x ∈ Icc (1/2 : ℝ) 2) ↦ deriv_norm_le hx.1 hx.2) hτ hσ
  simpa only [f, Real.norm_eq_abs] using h

/-- Each segment of the top edge lies in the midpoint disk used by `tip_arg_increment`.
The unoriented interval also covers the verifier's right-to-left traversal. -/
theorem midpoint_disk {u v x : ℝ} (hu : u ∈ Icc (1/2 : ℝ) 2) (hv : v ∈ Icc (1/2 : ℝ) 2)
    (hx : x ∈ uIcc u v) :
    ‖chi4.LFunction (vertical x 1127) - chi4.LFunction (vertical ((u + v)/2) 1127)‖ ≤
      2048 * |u - v| / 2 := by
  have hm : (u+v)/2 ∈ Icc (1/2 : ℝ) 2 := ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  have hx' : x ∈ Icc (1/2 : ℝ) 2 := ⟨(le_min hu.1 hv.1).trans hx.1, hx.2.trans (max_le hu.2 hv.2)⟩
  have hdist : |x - (u+v)/2| ≤ |u-v|/2 := by
    rcases le_total u v with huv | hvu
    · rw [uIcc_of_le huv] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr huv), abs_le]; constructor <;> linarith [hx.1, hx.2]
    · rw [uIcc_of_ge hvu] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_le]; constructor <;> linarith [hx.1, hx.2]
  linarith only [horizontal_lipschitz hx' hm, hdist]

end Fujii.SharpnessTopEdge
