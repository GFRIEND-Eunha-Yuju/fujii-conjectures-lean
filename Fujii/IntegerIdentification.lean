import Fujii.MellinShift
import Fujii.IntegerConvolution
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! On the `a = 1` slice, one more unit of Mellin order convolves the inverse kernel
with the exponential. This identifies every positive integer order with Fujii's recursive kernel. -/
noncomputable section
open Complex MeasureTheory Set

namespace Fujii

private def gammaStep (r x t v : ℝ) : ℂ :=
  inverseIntegrand 1 r x (vertical 1 t) *
    ((Real.exp (-v) : ℂ) * (v : ℂ) ^ (vertical 1 t - 1))

/-- On `Re s = 1`, the norm of the Gamma-integral factor is exactly `exp (-v)` for `v > 0`. -/
private lemma gammaStep_integrable {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    Integrable (Function.uncurry (gammaStep r x)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hline := inverseIntegrand_verticalIntegrable (a := 1) (σ := 1) one_pos hr hx one_pos
  have hexp : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) one_pos
  have hfactor : Measurable (fun p : ℝ × ℝ =>
      (Real.exp (-p.2) : ℂ) * (p.2 : ℂ) ^ (vertical 1 p.1 - 1)) := by
    unfold vertical
    fun_prop
  have hv : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi 0)), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  apply (hline.norm.mul_prod hexp).mono' (hline.aestronglyMeasurable.comp_fst.mul
    hfactor.aestronglyMeasurable)
  filter_upwards [hv] with p hp
  change ‖inverseIntegrand 1 r x (vertical 1 p.1) *
      ((Real.exp (-p.2) : ℂ) * (p.2 : ℂ) ^ (vertical 1 p.1 - 1))‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

private lemma gammaStep_rescale {x v : ℝ} (hx : 0 < x) (hv : 0 < v) (r t : ℝ) :
    gammaStep r x t v = (Real.exp (-v) : ℂ) / v * inverseIntegrand 1 r (x / v) (vertical 1 t) := by
  have hne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  unfold gammaStep inverseIntegrand
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le hv.le, Complex.cpow_sub _ _ hne,
    Complex.cpow_one]
  simp only [Complex.cpow_neg, div_eq_mul_inv, inv_inv]
  ring

/-- Euler's integral for the factor `Gamma s` gives one exponential Mellin convolution. -/
theorem inverseKernel_one_add_one {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    inverseKernel 1 (r + 1) x =
      ∫ v in Ioi (0 : ℝ), (Real.exp (-v) : ℂ) / v * inverseKernel 1 r (x / v) := by
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hinv (q y : ℝ) : inverseKernel 1 q y =
      c * ∫ t : ℝ, inverseIntegrand 1 q y (vertical 1 t) := by
    simp only [c, inverseKernel, mellinInv, Complex.real_smul, smul_eq_mul, inverseIntegrand, vertical]
  have hgamma (t : ℝ) : inverseIntegrand 1 (r + 1) x (vertical 1 t) =
      ∫ v in Ioi (0 : ℝ), gammaStep r x t v := by
    have hpos : 0 < (vertical 1 t).re := by simp
    simp only [gammaStep, integral_const_mul]
    change _ = inverseIntegrand 1 r x (vertical 1 t) * (vertical 1 t).GammaIntegral
    rw [← Complex.Gamma_eq_integral hpos]
    simp only [inverseIntegrand, mellinSymbol_add, mellinSymbol_one (a := 1) one_pos hpos,
      Complex.ofReal_one, div_one, mul_assoc]
  calc
    inverseKernel 1 (r + 1) x = c * ∫ t : ℝ, ∫ v in Ioi (0 : ℝ), gammaStep r x t v := by
      rw [hinv]; simp_rw [hgamma]
    _ = c * ∫ v in Ioi (0 : ℝ), ∫ t : ℝ, gammaStep r x t v :=
      congrArg (c * ·) (integral_integral_swap (gammaStep_integrable hr hx))
    _ = ∫ v in Ioi (0 : ℝ), (Real.exp (-v) : ℂ) / v * inverseKernel 1 r (x / v) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      simp_rw [gammaStep_rescale hx hv r]
      rw [integral_const_mul, hinv]
      ring

/-- On the positive axis `K_{1,k}` equals the recursive real kernel `ξ(·,k)` at every `k ≥ 1`. -/
theorem inverseKernel_one_nat_eq_integerKernel {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    inverseKernel 1 (k : ℝ) x = (integerKernel k x : ℂ) := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k generalizing x with
    | zero =>
      simpa [inverseKernel, integerKernel_one, expKernel] using
        (mellinInv_symbol_one (a := 1) (σ := 1) one_pos one_pos hx)
    | succ k ih =>
      rw [Nat.cast_succ, inverseKernel_one_add_one (by positivity) hx, integerKernel_succ,
        ← integral_complex_ofReal]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      dsimp only
      rw [ih (div_pos hx hv), Complex.ofReal_div, Complex.ofReal_mul]
      ring

end Fujii
