import Fujii.MellinShift
import Fujii.TangencyMellin

/-! # Mellin contour shifts for the §4 tangency mesh

On the iterated slice `a = 1`, the four weights use the same branch of `logGamma`
as the Mellin symbol. The weighted kernel and every finite prime polynomial can
be shifted between real parts at least one. The full prime series can be shifted
between real parts strictly greater than one. The normalized lines carry `1/(2π)`.
Their log scale is arbitrary, including the translations that occur in Fourier aliases.
-/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval BigOperators
namespace Fujii.Tangency.MeshShift

/-- Weight for the value, first and second log-scale derivatives, or order derivative. -/
inductive Weight where
  | one | linear | quadratic | logGamma
  deriving DecidableEq

/-- The weight is evaluated at the point on the *current* contour. -/
def Weight.eval : Weight → ℂ → ℂ
  | .one, _ => 1
  | .linear, z => z
  | .quadratic, z => z ^ 2
  | .logGamma, z => Fujii.logGamma z

private lemma Weight.differentiableAt (w : Weight) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ w.eval z := by
  cases w with
  | one => exact differentiableAt_const _
  | linear => exact differentiableAt_id
  | quadratic => exact differentiableAt_id.pow 2
  | logGamma => exact differentiableAt_logGamma hz

/-- One quadratic majorant for all four weights on the mesh strip. -/
theorem Weight.norm_eval_vertical_le (w : Weight) {d : ℝ} (hd : 1 ≤ d) (t : ℝ) :
    ‖w.eval (vertical d t)‖ ≤ (1 + d + |t|) ^ 2 := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hnorm : ‖vertical d t‖ ≤ d + |t| := by
    simpa [vertical, Real.norm_eq_abs, abs_of_nonneg hd0] using
      norm_add_le (d : ℂ) ((t : ℂ) * I)
  cases w with
  | one => simp only [Weight.eval, norm_one]; nlinarith only [hd, abs_nonneg t, sq_nonneg (d + |t|)]
  | linear => exact hnorm.trans (by nlinarith only [hd, abs_nonneg t, sq_nonneg (d + |t|)])
  | quadratic =>
    simp only [Weight.eval, norm_pow]
    gcongr
    linarith only [hnorm]
  | logGamma => exact norm_logGamma_vertical_le hd t

/-- The weighted Mellin symbol at real log scale `v`. A prime `p` uses `v = y - log p`. -/
def integrand (w : Weight) (r v : ℝ) (z : ℂ) : ℂ :=
  w.eval z * mellinSymbol 1 r z * Complex.exp (z * v)

private theorem differentiableAt_integrand (w : Weight) (r v : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (integrand w r v) z :=
  ((w.differentiableAt hz).mul ((analyticOnNhd_mellinSymbol one_pos r z hz).differentiableAt)).mul
    ((differentiableAt_id.mul_const (v : ℂ)).cexp)

/-- The Euler estimate of order four absorbs the quadratic weight, uniformly over the
order box and the strip. The log-scale factor stays explicit even for negative `v`. -/
theorem integrand_strip_decay {r₀ r₁ l b : ℝ} (hr₀ : 0 < r₀) (hl : 1 ≤ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Weight), ∀ r ∈ Icc r₀ r₁, ∀ d ∈ Icc l b, ∀ v t : ℝ,
      ‖integrand w r v (vertical d t)‖ ≤ C * Real.exp (d * v) / (1 + |t|) ^ 2 := by
  obtain ⟨A, hA, hM⟩ := mellinSymbol_polyBound_box (a₀ := 1) (a₁ := 1) (r₁ := r₁) (b := b)
    one_pos hr₀ (zero_lt_one.trans_le hl) 4
  refine ⟨(1 + b) ^ 2 * A, mul_nonneg (sq_nonneg _) hA, ?_⟩
  intro w r hr d hd v t
  have hb : 0 ≤ b := zero_le_one.trans (hl.trans (hd.1.trans hd.2))
  have hW : ‖w.eval (vertical d t)‖ ≤ (1 + b) ^ 2 * (1 + |t|) ^ 2 := by
    apply (w.norm_eval_vertical_le (hl.trans hd.1) t).trans
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith only [hl, hd.1, abs_nonneg t])
    nlinarith only [hd.2, mul_nonneg hb (abs_nonneg t)]
  have hE : ‖Complex.exp (vertical d t * (v : ℂ))‖ = Real.exp (d * v) := by
    simp [Complex.norm_exp]
  calc
    ‖integrand w r v (vertical d t)‖ = ‖w.eval (vertical d t)‖ *
        ‖mellinSymbol 1 r (vertical d t)‖ * Real.exp (d * v) := by simp only [integrand, norm_mul, hE]
    _ ≤ ((1 + b) ^ 2 * (1 + |t|) ^ 2) * (A / (1 + |t|) ^ 4) * Real.exp (d * v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hW (hM 1 (by simp) r hr d hd t) (norm_nonneg _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (Real.exp_pos _).le
    _ = _ := by field_simp [show 1 + |t| ≠ 0 by positivity]

/-- Continuity on each positive vertical line, for any real order and log scale. -/
theorem continuous_integrand (w : Weight) {d : ℝ} (hd : 0 < d) (r v : ℝ) :
    Continuous (fun t : ℝ ↦ integrand w r v (vertical d t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (differentiableAt_integrand w r v (z := vertical d t) (by simpa using hd)).continuousAt.comp
    (show ContinuousAt (vertical d) t by unfold vertical; fun_prop)

/-- Absolute convergence of the full vertical integral for each weight. -/
theorem integrand_integrable (w : Weight) {d r : ℝ} (hd : 1 ≤ d) (hr : 0 < r) (v : ℝ) :
    Integrable (fun t : ℝ ↦ integrand w r v (vertical d t)) := by
  obtain ⟨C, _, hC⟩ := integrand_strip_decay (r₁ := r) (b := d) hr hd
  have hc := continuous_integrand w (zero_lt_one.trans_le hd) r v
  apply ((integrable_one_add_norm (E := ℝ) (r := (2 : ℝ)) (by norm_num)).const_mul
    (C * Real.exp (d * v))).mono' hc.aestronglyMeasurable
  refine .of_forall fun t ↦ ?_
  simpa only [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|), Real.rpow_two,
    div_eq_mul_inv] using hC w r (by simp) d (by simp) v t

/-- Finite-height contour identity, with both horizontal sides in their signed orientation. -/
theorem integrand_rectangle (w : Weight) (r v : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (s t : ℝ) :
    (∫ u in d..e, integrand w r v (vertical u s)) - (∫ u in d..e, integrand w r v (vertical u t)) +
      I • (∫ h in s..t, integrand w r v (vertical e h)) - I • (∫ h in s..t, integrand w r v (vertical d h)) = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (integrand w r v) (vertical d s) (vertical e t) (by
    intro z hz
    have hRe : z.re ∈ uIcc d e := by simpa only [mem_preimage, vertical_re] using hz.1
    exact (differentiableAt_integrand w r v ((lt_min hd he).trans_le hRe.1)).differentiableWithinAt)
  simp only [vertical_re, vertical_im] at h
  exact h

/-- Full weighted vertical integrals at any two real parts at least one, in either order. -/
theorem integral_shift (w : Weight) {d e r : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 0 < r) (v : ℝ) :
    (∫ t : ℝ, integrand w r v (vertical d t)) = ∫ t : ℝ, integrand w r v (vertical e t) := by
  let H (t : ℝ) := ∫ u in d..e, integrand w r v (vertical u t)
  let V (u T : ℝ) := ∫ t in (-T)..T, integrand w r v (vertical u t)
  let L (u : ℝ) := ∫ t : ℝ, integrand w r v (vertical u t)
  obtain ⟨C, hC, hstrip⟩ := integrand_strip_decay (r₁ := r) (b := max d e) hr (le_min hd he)
  let B := C * Real.exp (max d e * |v|)
  have hH (t : ℝ) : ‖H t‖ ≤ B * (1 + |t|) ^ (-(2 : ℝ)) * |e - d| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have huu : u ∈ uIcc d e := uIoc_subset_uIcc hu
    have hu0 : 0 ≤ u := zero_le_one.trans ((le_min hd he).trans huu.1)
    have hv : u * v ≤ max d e * |v| := (mul_le_mul_of_nonneg_left (le_abs_self v) hu0).trans
      (mul_le_mul_of_nonneg_right huu.2 (abs_nonneg _))
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv]
    exact (hstrip w r (by simp) u huu v t).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv) hC) (sq_nonneg _))
  have hlim : Tendsto (fun t : ℝ ↦ B * (1 + t) ^ (-(2 : ℝ)) * |e - d|) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 : ℝ))).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [Function.comp_def] using (h.const_mul B).mul_const |e - d|
  have htop : Tendsto H atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [abs_of_nonneg ht] using hH t) hlim
  have hbot : Tendsto (fun t ↦ H (-t)) atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [abs_neg, abs_of_nonneg ht] using hH (-t)) hlim
  have hV (u : ℝ) (hu : 1 ≤ u) : Tendsto (V u) atTop (𝓝 (L u)) :=
    intervalIntegral_tendsto_integral (integrand_integrable w hu hr v) tendsto_neg_atTop_atBot tendsto_id
  have hrect (T : ℝ) : H (-T) - H T + I • V e T - I • V d T = 0 :=
    integrand_rectangle w r v (zero_lt_one.trans_le hd) (zero_lt_one.trans_le he) (-T) T
  have ht := ((hbot.sub htop).add ((hV e he).const_smul I)).sub ((hV d hd).const_smul I)
  simp only [sub_self, zero_add, hrect] at ht
  have hi : I * L e = I * L d := sub_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds)
  exact (mul_left_cancel₀ I_ne_zero hi).symm

/-- Contribution of the signed coefficient at `n` to the weighted line. -/
def primeLineTerm (w : Weight) (d r y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  integrand w r y (vertical d t) * LSeries.term (fun k ↦ (primeCoeff k : ℂ)) (vertical d t) n

/-- Removing `n⁻ˢ` translates the real log scale by `-log n`. The zero term vanishes. -/
theorem primeLineTerm_factor (w : Weight) (d r y : ℝ) (n : ℕ) (t : ℝ) :
    primeLineTerm w d r y n t = (primeCoeff n : ℂ) * integrand w r (y - Real.log n) (vertical d t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeLineTerm, primeCoeff]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold primeLineTerm integrand
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnC,
    show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hp.le,
    Complex.ofReal_sub, mul_sub, Complex.exp_sub, mul_comm (vertical d t) ((Real.log n : ℝ) : ℂ)]
  ring

lemma primeLineTerm_integrable (w : Weight) {d r : ℝ} (hd : 1 ≤ d) (hr : 0 < r) (y : ℝ) (n : ℕ) :
    Integrable (primeLineTerm w d r y n) := by
  rw [funext (primeLineTerm_factor w d r y n)]
  exact (integrand_integrable w hd hr _).const_mul _

/-- The complete integral of a single coefficient is independent of the Mellin line. -/
theorem primeLineTerm_integral_shift (w : Weight) {d e r : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hr : 0 < r) (y : ℝ) (n : ℕ) :
    (∫ t : ℝ, primeLineTerm w d r y n t) = ∫ t : ℝ, primeLineTerm w e r y n t := by
  simp_rw [primeLineTerm_factor, integral_const_mul]
  rw [integral_shift w hd he hr]

/-- The actual Mellin integrand with the signed prime series restricted to `P`. -/
def truncatedTerm (w : Weight) (d r y : ℝ) (P : Finset ℕ) (t : ℝ) : ℂ :=
  w.eval (vertical d t) * mellinSymbol 1 r (vertical d t) *
    (∑ n ∈ P, LSeries.term (fun k ↦ (primeCoeff k : ℂ)) (vertical d t) n) *
    Complex.exp (vertical d t * y)

/-- Finite prime polynomial on the line `d`, with the same normalization as `Tangency.line`. -/
def truncatedLine (w : Weight) (d r y : ℝ) (P : Finset ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, truncatedTerm w d r y P t

theorem truncatedTerm_eq_sum (w : Weight) (d r y : ℝ) (P : Finset ℕ) (t : ℝ) :
    truncatedTerm w d r y P t = ∑ n ∈ P, primeLineTerm w d r y n t := by
  simp only [truncatedTerm, primeLineTerm, integrand, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

theorem continuous_truncatedTerm (w : Weight) {d : ℝ} (hd : 0 < d) (r y : ℝ) (P : Finset ℕ) :
    Continuous (truncatedTerm w d r y P) := by
  rw [funext (truncatedTerm_eq_sum w d r y P)]
  apply continuous_finsetSum P
  intro n _
  rw [funext (primeLineTerm_factor w d r y n)]
  exact continuous_const.mul (continuous_integrand w hd r _)

theorem truncatedTerm_integrable (w : Weight) {d r : ℝ} (hd : 1 ≤ d) (hr : 0 < r) (y : ℝ)
    (P : Finset ℕ) : Integrable (truncatedTerm w d r y P) := by
  rw [funext (truncatedTerm_eq_sum w d r y P)]
  exact integrable_finsetSum P fun n _ ↦ primeLineTerm_integrable w hd hr y n

/-- Contour shift before the `1/(2π)` normalization, also used by Fourier coefficients. -/
theorem truncatedIntegral_shift (w : Weight) {d e r : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 0 < r)
    (y : ℝ) (P : Finset ℕ) :
    (∫ t : ℝ, truncatedTerm w d r y P t) = ∫ t : ℝ, truncatedTerm w e r y P t := by
  simp_rw [truncatedTerm_eq_sum]
  rw [integral_finsetSum P (fun n _ ↦ primeLineTerm_integrable w hd hr y n),
    integral_finsetSum P (fun n _ ↦ primeLineTerm_integrable w he hr y n)]
  exact Finset.sum_congr rfl fun n _ ↦ primeLineTerm_integral_shift w hd he hr y n

/-- Equality of the normalized, complex Mellin integrals for an arbitrary finite cutoff. -/
theorem truncatedLine_shift (w : Weight) {d e r : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 0 < r)
    (y : ℝ) (P : Finset ℕ) : truncatedLine w d r y P = truncatedLine w e r y P := by
  unfold truncatedLine
  rw [truncatedIntegral_shift w hd he hr]

private lemma signedTerm_summable {d : ℝ} (hd : 1 < d) (t : ℝ) :
    LSeriesSummable (fun k ↦ (primeCoeff k : ℂ)) (vertical d t) := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := 1) (by simpa using hd)
  exact ⟨1, fun n _ ↦ by simpa using abs_primeCoeff_le n⟩

/-- Summable `L¹` norms on the half-plane of absolute convergence of the prime series. -/
theorem summable_integral_norm_primeLineTerm (w : Weight) {d : ℝ} (hd : 1 < d) (r y : ℝ) :
    Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖primeLineTerm w d r y n t‖) := by
  let p := fun (t : ℝ) (n : ℕ) ↦ LSeries.term (fun k ↦ (primeCoeff k : ℂ)) (vertical d t) n
  have hn (n : ℕ) (t : ℝ) : ‖p t n‖ = ‖p 0 n‖ := by simp only [p, LSeries.norm_term_eq, vertical_re]
  have h (n : ℕ) (t : ℝ) : ‖primeLineTerm w d r y n t‖ = ‖integrand w r y (vertical d t)‖ * ‖p 0 n‖ := by
    change ‖integrand w r y (vertical d t) * p t n‖ = _
    rw [norm_mul, hn]
  simp_rw [h, integral_mul_const]
  exact (signedTerm_summable hd 0).norm.mul_left _

/-- Taking the sum of the normalized single-coefficient integrals yields the existing full line. -/
theorem hasSum_primeLine_fullLine (w : Weight) {d r : ℝ} (hd : 1 < d) (hr : 0 < r) (y : ℝ) :
    HasSum (fun n : ℕ ↦ (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, primeLineTerm w d r y n t)
      (Fujii.Tangency.line d r y (fun t ↦ w.eval (vertical d t))) := by
  have h := (hasSum_integral_of_summable_integral_norm (primeLineTerm_integrable w hd.le hr y)
    (summable_integral_norm_primeLineTerm w hd r y)).const_smul (1 / (2 * Real.pi) : ℝ)
  have heq (t : ℝ) : (∑' n, primeLineTerm w d r y n t) = term d r y (fun h ↦ w.eval (vertical d h)) t := by
    simp only [primeLineTerm, tsum_mul_left, term, racePrimeFourier, LSeries, integrand]
    ring
  simpa only [heq, line] using h

/-- The full signed prime race, with each analytic weight evaluated on its own line. -/
theorem fullLine_shift (w : Weight) {d e r : ℝ} (hd : 1 < d) (he : 1 < e) (hr : 0 < r) (y : ℝ) :
    Fujii.Tangency.line d r y (fun t ↦ w.eval (vertical d t)) =
      Fujii.Tangency.line e r y (fun t ↦ w.eval (vertical e t)) := by
  rw [← (hasSum_primeLine_fullLine w hd hr y).tsum_eq, ← (hasSum_primeLine_fullLine w he hr y).tsum_eq]
  exact tsum_congr fun n ↦ congrArg ((1 / (2 * Real.pi) : ℝ) • ·) (primeLineTerm_integral_shift w hd.le he.le hr y n)

end Fujii.Tangency.MeshShift
