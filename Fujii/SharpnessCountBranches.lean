import Fujii.SharpnessZeroCatalog
import Vendor.GoldbachLean.LeanLab.PNTPort.StrongPNT.ZetaConj
import Mathlib.NumberTheory.ZetaValues

/-! Logarithmic branches for the beta completion and the right side of the count. -/
noncomputable section
open Complex Set GBLinnikMajorAnalyticCompletedZeros.Primitive
open scoped ComplexConjugate Topology
namespace Fujii.SharpnessZeroCount

/-- A single holomorphic logarithm of the archimedean factor on the positive half-plane. -/
def completionLog (s : ℂ) : ℂ :=
  (Real.log 4 : ℂ) * (s / 2) - (Real.log Real.pi : ℂ) * ((s + 1) / 2) + logGamma ((s + 1) / 2)

private lemma gamma_arg_pos {s : ℂ} (hs : 0 < s.re) : 0 < ((s + 1) / 2).re := by
  simp; linarith

lemma completionLog_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ completionLog s := by
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (w+1)/2) s := (analyticAt_id.add analyticAt_const).div_const
  exact ((analyticAt_const.mul (analyticAt_id.div_const)).sub (analyticAt_const.mul hlin)).add
    ((analyticOnNhd_logGamma _ (gamma_arg_pos hs)).comp (f := fun w : ℂ ↦ (w+1)/2) hlin)

lemma completion_factor {s : ℂ} (hs : 0 < s.re) :
    betaCompletion s = Complex.exp (completionLog s) * chi4.LFunction s := by
  have ho : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 by decide]; norm_num
  have hC := (eq_div_iff (gamma_nonzero chi4 hs)).mp
    (chi4.LFunction_eq_completed_div_gammaFactor s (.inr (by decide)))
  have h4 : Complex.log 4 = (Real.log 4 : ℂ) := by simp
  rw [betaCompletion, completion, ← hC, ho.gammaFactor_def, Gammaℝ_def, completionLog,
    sub_eq_add_neg, Complex.exp_add, Complex.exp_add, exp_logGamma (gamma_arg_pos hs)]
  simp only [Nat.cast_ofNat, Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), h4,
    ← Complex.ofReal_log Real.pi_pos.le, neg_div, mul_neg]
  ring

lemma completionLog_critical_im (t : ℝ) : (completionLog (vertical (1/2) t)).im = SharpnessZeroCatalog.betaTheta t := by
  have h : (vertical (1/2) t + 1)/2 = vertical (3/4) (t/2) := by
    apply Complex.ext <;> simp; ring
  rw [completionLog, SharpnessZeroCatalog.betaTheta, h, Real.log_div (by norm_num) Real.pi_ne_zero]
  simp only [add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_ofNat_im, vertical_im]; ring

lemma completionLog_conj {s : ℂ} (hs : 0 < s.re) : completionLog (conj s) = conj (completionLog s) := by
  have h : (conj s + 1) / 2 = conj ((s + 1) / 2) := by simp [Complex.conj_ofNat]
  have hg : logGamma ((conj s + 1) / 2) = conj (logGamma ((s + 1) / 2)) := by
    rw [h, logGamma_conj (gamma_arg_pos hs)]
  simp only [completionLog, hg, map_add, map_sub, map_mul, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_ofNat]

lemma completionLog_real (x : ℝ) (hx : 0 < x) : (completionLog x).im = 0 := by
  have h := congrArg Complex.im (completionLog_conj (s := x) hx)
  simp only [Complex.conj_ofReal, Complex.conj_im] at h; linarith

lemma beta_conj (s : ℂ) : chi4.LFunction (conj s) = conj (chi4.LFunction s) :=
  LeanLab.PNTPort.DirichletZF.LFunction_conj chi4_ne_one
    ((ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one) s

lemma completion_reflected (s : ℂ) : betaCompletion (1-s) = betaCompletion s := by
  rw [betaCompletion_reflect, beta_rootNumber_one, one_mul]

lemma completion_conj (s : ℂ) : betaCompletion (conj s) = conj (betaCompletion s) := by
  have hpos {z : ℂ} (hz : 0 < z.re) : betaCompletion (conj z) = conj (betaCompletion z) := by
    rw [completion_factor (s := conj z) (by simpa using hz), completion_factor hz,
      map_mul, completionLog_conj hz, Complex.exp_conj, beta_conj]
  by_cases hs : 0 < s.re
  · exact hpos hs
  · have hs' : 0 < (1-s).re := by simp only [sub_re, one_re]; linarith
    have h := hpos hs'
    simpa only [map_sub, map_one, completion_reflected] using h

lemma completion_slope_split {s : ℂ} (hs : 0 < s.re) (hn : chi4.LFunction s ≠ 0) :
    logDeriv betaCompletion s = deriv completionLog s + logDeriv chi4.LFunction s := by
  have he : betaCompletion =ᶠ[𝓝 s] (fun z ↦ Complex.exp (completionLog z) * chi4.LFunction z) := by
    filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re).mem_nhds (x := s) hs] with z hz using completion_factor hz
  have hd := (completionLog_analytic hs).differentiableAt.hasDerivAt.cexp
  rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_fun_mul (f := fun z ↦ Complex.exp (completionLog z))
    (g := chi4.LFunction) s (Complex.exp_ne_zero _) hn hd.differentiableAt (analyticAt_beta s).differentiableAt,
    logDeriv_apply (fun z ↦ Complex.exp (completionLog z)), hd.deriv]
  field_simp [Complex.exp_ne_zero (completionLog s)]

/-- On the *whole* line of real part two, the principal logarithm is a single branch.
The Dirichlet tail after the term at one is bounded by the Basel sum minus one. -/
theorem right_edge_re_pos (t : ℝ) : 0 < (chi4.LFunction (vertical 2 t)).re := by
  let s := vertical 2 t
  let f := LSeries.term (fun n : ℕ ↦ chi4 (n : ZMod 4)) s
  let g := fun n : ℕ ↦ 1 / (n : ℝ)^2
  have hs : 1 < s.re := by norm_num [s]
  have hf : Summable f := chi4.LSeriesSummable_of_one_lt_re hs
  have hg : HasSum g (Real.pi^2/6) := hasSum_zeta_two
  have hf' := hf.sum_add_tsum_nat_add 2
  have hg' := hg.summable.sum_add_tsum_nat_add 2
  have f0 : f 0 = 0 := by simp [f]
  have f1 : f 1 = 1 := by simp [f]
  rw [Finset.sum_range_succ, Finset.sum_range_one, f0, f1, zero_add] at hf'
  rw [Finset.sum_range_succ, Finset.sum_range_one, hg.tsum_eq] at hg'
  rw [show g 0 = 0 by norm_num [g], show g 1 = 1 by norm_num [g], zero_add] at hg'
  have hterm (n : ℕ) : ‖f (n+2)‖ ≤ g (n+2) := by
    rw [show f (n+2) = LSeries.term _ s (n+2) from rfl, LSeries.norm_term_eq]
    simp only [show n+2 ≠ 0 by omega, ite_false, s, vertical_re, Real.rpow_two, g]
    exact div_le_div_of_nonneg_right (chi4.norm_le_one _) (sq_nonneg _)
  have hfs := (summable_nat_add_iff 2).mpr hf
  have hgs := (summable_nat_add_iff 2).mpr hg.summable
  have hbound := (norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hterm hgs)
  have hsmall : Real.pi^2/6 < 2 := by
    nlinarith only [Real.pi_lt_d2, Real.pi_pos, mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d2]
  have hn := Complex.re_le_norm (-(∑' n, f (n+2)))
  rw [Complex.neg_re, norm_neg] at hn
  change 0 < (chi4.LFunction s).re
  rw [chi4.LFunction_eq_LSeries hs]
  change 0 < (∑' n, f n).re
  rw [← hf', add_re, one_re]
  change (1:ℝ) + ∑' n, g (n+2) = Real.pi^2/6 at hg'
  linarith only [hn, hbound, hg', hsmall]

lemma right_base_arg : (chi4.LFunction (vertical 2 0)).arg = 0 := by
  have he : vertical 2 0 = (2:ℂ) := by simp [vertical]
  have h := beta_conj (2:ℂ)
  rw [Complex.conj_ofNat] at h
  have hr := Complex.conj_eq_iff_re.mp h.symm
  rw [he, ← hr]
  apply Complex.arg_ofReal_of_nonneg
  simpa only [he] using (right_edge_re_pos 0).le

end Fujii.SharpnessZeroCount
