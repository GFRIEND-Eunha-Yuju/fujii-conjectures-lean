import Fujii.FractionalSmallScaleContour
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv

/-! # The precise saddle asymptotic in the proof of Theorem 3.3

The order-one exponential kernel normalizes the Mellin integral exactly.
Log-convexity localizes the saddle within one unit of `z = t^(a/r)`.
The limit of the centered integral then supplies the Gaussian constant. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Fujii.SmallScaleSaddle
open private psi drift_one exists_line massFactor massFactor_pos at_saddle from Fujii.FractionalSmallScaleContour
open private coordinates moment_bound from Fujii.FractionalSmallScaleMoments
open private wave_norm_le wave_integrable envelope envelope_integrable from Fujii.FractionalSmallScaleSaddle

private lemma psi_deriv {c : ℝ} (hc : 0 < c) :
    HasDerivAt (Real.log ∘ Real.Gamma) (psi c) c := by
  refine (hasDerivAt_logGamma_digamma (z := (c : ℂ)) hc).real_of_complex.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hc] with x hx
  simp only [Function.comp_apply, logGamma_real hx, Complex.ofReal_re]

private lemma gamma_slope {c : ℝ} (hc : 0 < c) :
    slope (Real.log ∘ Real.Gamma) c (c + 1) = Real.log c := by
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, Real.Gamma_add_one hc.ne',
    Real.log_mul hc.ne' (Real.Gamma_pos_of_pos hc).ne']
  ring

private lemma psi_bounds {c : ℝ} (hc : 1 < c) : Real.log (c-1) ≤ psi c ∧ psi c ≤ Real.log c := by
  have h0 := zero_lt_one.trans hc
  have hm : 0 < c - 1 := sub_pos.mpr hc
  have hd := psi_deriv h0
  rw [← hd.deriv, ← gamma_slope hm, ← gamma_slope h0, sub_add_cancel]
  exact ⟨Real.convexOn_log_Gamma.slope_le_deriv hm h0 (by linarith) hd.differentiableAt,
    Real.convexOn_log_Gamma.deriv_le_slope h0 (show 0 < c+1 by linarith) (by linarith) hd.differentiableAt⟩

private lemma exists_saddle {z : ℝ} (hz : 2 ≤ z) :
    ∃ c : ℝ, z ≤ c ∧ c ≤ z+1 ∧ psi c = Real.log z := by
  have hz0 : 0 < z := by linarith
  obtain ⟨c,hc,he⟩ := exists_line (show (0:ℝ) < 2 by norm_num) one_pos
    (y := Real.log z) (by rw [one_mul]; exact (psi_bounds one_lt_two).2.trans (Real.log_le_log (by norm_num) hz))
  rw [drift_one,one_mul] at he
  have hb := psi_bounds (one_lt_two.trans_le hc)
  rw [he] at hb
  have h₁ := (Real.log_le_log_iff (show 0 < c-1 by linarith) hz0).mp hb.1
  exact ⟨c, (Real.log_le_log_iff hz0 (by linarith)).mp hb.2, by linarith, he⟩

private lemma cos_cubic (x : ℝ) : Real.cos x - 1 + x^2/2 ≤ |x|^3 := by
  by_cases hx : |x| ≤ 1
  · have h := mul_le_mul (Real.abs_sub_sin_le x)
      ((abs_add_le x (Real.sin x)).trans (show |x| + |Real.sin x| ≤ 2 * |x| by
        linarith only [Real.abs_sin_le_abs (x := x)])) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    have h' := (le_abs_self _).trans h
    have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ |x|^3 by positivity)
    nlinarith only [h', hh, Real.sin_sq_add_cos_sq x, sq_nonneg (1 - Real.cos x),
      show 0 ≤ |x|^3 by positivity]
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (sq_nonneg |x|)
    rw [sq_abs] at hh
    rw [pow_succ |x| 2, sq_abs]
    linarith only [hh, sq_nonneg x, Real.cos_le_one x]

private lemma density_bounds {v : ℝ} (hv : 0 < v) (c : ℝ) :
    Real.exp (-c*v) ≤ v^2 * levyDensity 1 c v ∧
    v^2 * levyDensity 1 c v ≤ (1+v) * Real.exp (-c*v) := by
  constructor
  · have hg : 0 < 1 - Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have heg : 1 - Real.exp (-v) ≤ v := by linarith only [Real.add_one_le_exp (-v)]
    rw [levyDensity,neg_one_mul,mul_div_assoc',le_div_iff₀ (mul_pos hv hg)]
    simpa only [sq,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heg hv.le) (Real.exp_pos (-c*v)).le
  · apply le_of_mul_le_mul_left _ hv
    convert moment_bound (c := c) hv using 1 <;> ring

private lemma local_error {v : ℝ} (hv : 0 < v) (c t : ℝ) :
    |(levyIntegrand 1 c t v).re + (t^2/2)*Real.exp (-c*v)| ≤
      t^2/2 * (v * Real.exp (-c*v)) + |t|^3 * (v * Real.exp (-c*v) + v^2 * Real.exp (-c*v)) := by
  rw [(coordinates c t v).1,abs_le]
  have hd := (levyDensity_pos one_pos hv c).le
  have hb := density_bounds hv c
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x := t*v)) hd
    have hu := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg t)
    linarith only [h,hu,show 0 ≤ |t|^3 * (v * Real.exp (-c*v) + v^2 * Real.exp (-c*v)) by positivity]
  · have h := mul_le_mul_of_nonneg_right (cos_cubic (t*v)) hd
    rw [abs_mul, abs_of_pos hv] at h
    have hl := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg t)
    have hu := mul_le_mul_of_nonneg_left (moment_bound (c := c) hv) (show 0 ≤ |t|^3 by positivity)
    linarith only [h,hl,hu,show 0 ≤ t^2/2 * (v * Real.exp (-c*v)) by positivity]

private lemma integrated_error {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |(centered c t).re + t^2/2 * (1/c)| ≤ t^2/2 * (1/c^2) + |t|^3 * (1/c^2 + 2/c^3) := by
  let m₀ := fun v : ℝ => Real.exp (-c*v)
  let m₁ := fun v : ℝ => v * Real.exp (-c*v)
  let m₂ := fun v : ℝ => v^2 * Real.exp (-c*v)
  have h₀ : IntegrableOn m₀ (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have h₁ : IntegrableOn m₁ (Ioi 0) := by
    simpa [m₁] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) one_pos hc
  have h₂ : IntegrableOn m₂ (Ioi 0) := by
    simpa [m₂] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (by norm_num) one_pos hc
  have val₀ : (∫ v in Ioi (0:ℝ), m₀ v) = 1/c := by
    simpa [m₀] using integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have val₁ : (∫ v in Ioi (0:ℝ), m₁ v) = 1/c^2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) one_pos (by norm_num) hc
    norm_num [m₁, Real.rpow_neg hc.le, Real.Gamma_nat_eq_factorial, one_div] at h ⊢
    exact h
  have val₂ : (∫ v in Ioi (0:ℝ), m₂ v) = 2/c^3 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) one_pos (by norm_num) hc
    norm_num [m₂, Real.rpow_neg hc.le, Real.Gamma_nat_eq_factorial, div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hi := integrableOn_levyIntegrand one_pos hc t
  have hre : (∫ v in Ioi (0:ℝ), (levyIntegrand 1 c t v).re) = (centered c t).re := integral_re hi
  have hir : IntegrableOn (fun v => (levyIntegrand 1 c t v).re) (Ioi 0) := hi.re
  rw [← hre, ← val₀, ← integral_const_mul, ← integral_add hir (h₀.const_mul _)]
  calc
    _ ≤ ∫ v in Ioi (0:ℝ), ‖(levyIntegrand 1 c t v).re + t^2/2*m₀ v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in Ioi (0:ℝ), t^2/2 * m₁ v + |t|^3 * (m₁ v + m₂ v) := by
      apply integral_mono_ae (hir.add (h₀.const_mul _)).norm
        ((h₁.const_mul _).add ((h₁.add h₂).const_mul _))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      exact local_error hv c t
    _ = _ := by
      have hsum : IntegrableOn (fun v => m₁ v + m₂ v) (Ioi 0) := h₁.add h₂
      rw [integral_add (h₁.const_mul _) (hsum.const_mul _), integral_const_mul,
        integral_const_mul,integral_add h₁ h₂,val₁,val₂]

private lemma centered_re_limit (u : ℝ) :
    Tendsto (fun s : ℝ => (centered (s^2) (s*u)).re) atTop (𝓝 (-(u^2/2))) := by
  have h₁ : Tendsto (fun s : ℝ => s^2) atTop atTop := tendsto_pow_atTop (by decide)
  have h₂ : Tendsto (fun s : ℝ => (u^2/2) / s^2 + |u|^3 / s * (1 + 2/s^2)) atTop (𝓝 0) := by
    simpa using (h₁.const_div_atTop (u^2/2)).add ((tendsto_id.const_div_atTop (|u|^3)).mul
      (tendsto_const_nhds (x := (1:ℝ)) |>.add (h₁.const_div_atTop 2)))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h₂)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [Real.dist_eq,sub_neg_eq_add]
  have h := integrated_error (sq_pos_of_pos hs) (s*u)
  rw [abs_mul, abs_of_pos hs, show (s*u)^2/2 * (1/s^2) = u^2/2 by field_simp] at h
  exact h.trans_eq (by field_simp)

private lemma centered_im_limit (u : ℝ) :
    Tendsto (fun s : ℝ => (centered (s^2) (s*u)).im) atTop (𝓝 0) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).const_div_atTop (|u|^3)))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  simpa only [Real.dist_eq,sub_zero, id] using centered_im_bound hs u

private def mass (r s : ℝ) : ℝ := (∫ u, wave r s u).re

private lemma mass_limit {r s : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : Tendsto r atTop (𝓝 b)) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => mass (r n) (s n)) atTop (𝓝 (Real.sqrt (2*Real.pi/b))) := by
  have hm : 0 < b/2 := by positivity
  have he := (hr.eventually_const_lt (show b/2 < b by linarith)).and (hs.eventually (eventually_ge_atTop 1))
  let f := fun (n : ℕ) (u : ℝ) => (wave (r n) (s n) u).re
  let g := fun (u : ℝ) => Real.exp (-(b/2)*u^2)
  have hi : Tendsto (fun n => ∫ u, f n u) atTop (𝓝 (∫ u, g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (envelope (b/2 * decayConstant)) ?_ ?_
      (envelope_integrable (mul_pos hm decayConstant_pos)) ?_
    · filter_upwards [he] with n hn using (wave_integrable hm hn.1.le hn.2).re.aestronglyMeasurable
    · filter_upwards [he] with n hn
      exact .of_forall fun u => (Complex.abs_re_le_norm _).trans (wave_norm_le hm hn.1.le hn.2 u)
    · refine .of_forall fun u => ?_
      have hc := Real.continuous_cos.continuousAt.tendsto.comp (hr.mul ((centered_im_limit u).comp hs))
      have h := (hr.mul ((centered_re_limit u).comp hs)).rexp.mul hc
      simpa only [f,g,wave,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,add_zero,mul_zero,Real.cos_zero,mul_one,Function.comp_def,
        show b * -(u^2 / 2) = -(b/2)*u^2 by ring] using h
  have hg : (∫ u, g u) = Real.sqrt (2*Real.pi/b) := by
    unfold g; rw [integral_gaussian,show Real.pi / (b/2) = 2*Real.pi/b by ring]
  rw [hg] at hi
  refine hi.congr' ?_
  filter_upwards [he] with n hn using integral_re (wave_integrable hm hn.1.le hn.2)

private def gaussian (r : ℝ) := Real.sqrt (2 * Real.pi / r)

private lemma gaussian_pos {r : ℝ} (hr : 0 < r) : 0 < gaussian r := by
  unfold gaussian; positivity

private lemma gaussian_factor {B : ℝ} (hB : 0 < B) (r : ℝ) :
    Real.sqrt B / (B^(1-r) * (Real.sqrt B)^r) = B^((r-1)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le, ← Real.rpow_add hB, ← Real.rpow_sub hB]
  congr 1; ring

private lemma gaussian_scale {z r : ℝ} (hz : 0 < z) (hr : 0 < r) :
    (Real.sqrt z / (2*Real.pi))^(1-r) * (gaussian r / (gaussian 1)^r) =
      (2*Real.pi)^((r-1)/2) * r^(-(1:ℝ)/2) * z^((1-r)/2) := by
  have hB : 0 < 2*Real.pi := by positivity
  rw [← gaussian_factor hB r, Real.div_rpow (Real.sqrt_nonneg z) hB.le,
    show r^(-(1:ℝ)/2) = (Real.sqrt r)⁻¹ by
      rw [neg_div, Real.rpow_neg hr.le, Real.sqrt_eq_rpow],
    show z^((1-r)/2) = (Real.sqrt z)^(1-r) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz.le]; congr 1; ring]
  unfold gaussian
  rw [div_one, Real.sqrt_div hB.le]
  ring

private lemma kernel_value {r z s : ℝ} (hr : 0 < r) (hz : 0 < z) (hs : 0 < s)
    (he : psi (s^2) = Real.log z) :
    (inverseKernel 1 r (z^r)).re = s / (2*Real.pi) *
      (Real.Gamma (s^2) * z^(-(s^2)))^r * mass r s := by
  have hx := Real.rpow_pos_of_pos hz r
  rw [at_saddle hr hs hx (by rw [Real.log_rpow hz, drift_one, he]), Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, massFactor,
    Real.mul_rpow (Real.Gamma_pos_of_pos (sq_pos_of_pos hs)).le (Real.rpow_pos_of_pos hz _).le,
    ← Real.rpow_mul hz.le, ← Real.rpow_mul hz.le, mul_comm r (-(s^2)), mass]
  ring

private lemma eliminate_gamma {D Q M : ℝ} (hD : 0 < D) (hQ : 0 < Q) (hM : 0 < M)
    (r U : ℝ) :
    D * Q^r * U = D^(1-r) * (U / M^r) * (D*Q*M)^r := by
  rw [Real.rpow_sub hD, Real.rpow_one, Real.mul_rpow (mul_pos hD hQ).le hM.le,
    Real.mul_rpow hD.le hQ.le]
  field_simp [Real.rpow_pos_of_pos hD r, Real.rpow_pos_of_pos hM r]

private lemma normalized_kernel {a r t z s : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (hz : 0 < z) (hs : 0 < s) (he : psi (s^2) = Real.log z) (htz : t^a = z^r) :
    (inverseKernel a r t).re = a^(1-r) * (s / (2*Real.pi))^(1-r) *
      (mass r s / (mass 1 s)^r) * Real.exp (-r*z) := by
  have h₁ := kernel_value one_pos hz hs he
  rw [Real.rpow_one, inverseKernel, mellinInv_symbol_one one_pos one_pos hz,
    Complex.ofReal_re, expKernel, Real.rpow_one, Real.rpow_one] at h₁
  have hD : 0 < s/(2*Real.pi) := by positivity
  have hQ := mul_pos (Real.Gamma_pos_of_pos (sq_pos_of_pos hs)) (Real.rpow_pos_of_pos hz (-(s^2)))
  have hM : 0 < mass 1 s := pos_of_mul_pos_right ((Real.exp_pos _).trans_eq h₁) (mul_pos hD hQ).le
  rw [inverseKernel_eq_one_rpow ha hr ht, htz, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, kernel_value hr hz hs he,
    eliminate_gamma hD hQ hM, ← h₁, show -r*z = -z*r by ring, Real.exp_mul]
  ring

/-- The main term in the saddle estimate in the proof of Theorem 3.3, with
`z = t^(a/r)`. The denominator of the relative error is positive for positive parameters. -/
def mainTerm (a r t : ℝ) : ℝ :=
  let z := t^(a/r)
  a^(1-r) * (2*Real.pi)^((r-1)/2) * r^(-(1:ℝ)/2) * z^((1-r)/2) * Real.exp (-r*z)

theorem mainTerm_pos {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) :
    0 < mainTerm a r t := by
  unfold mainTerm; dsimp; positivity

private lemma ratio_eq {a r t z s : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (hz : z = t^(a/r)) (hs : 0 < s) (he : psi (s^2) = Real.log z) :
    (inverseKernel a r t).re / mainTerm a r t =
      (s / Real.sqrt z)^(1-r) * (mass r s / (mass 1 s)^r) / (gaussian r / (gaussian 1)^r) := by
  have hz0 : 0 < z := hz.symm ▸ Real.rpow_pos_of_pos ht _
  have htz : t^a = z^r := by rw [hz, ← Real.rpow_mul ht.le, div_mul_cancel₀ _ hr.ne']
  have hd : mainTerm a r t = a^(1-r) * ((Real.sqrt z / (2*Real.pi))^(1-r) *
      (gaussian r / (gaussian 1)^r)) * Real.exp (-r*z) := by
    rw [gaussian_scale hz0 hr]; unfold mainTerm; rw [← hz]; ring
  rw [normalized_kernel ha hr ht hz0 hs he htz, hd,
    show s / (2*Real.pi) = s / Real.sqrt z * (Real.sqrt z / (2*Real.pi)) by
      field_simp [Real.sqrt_pos_of_pos hz0],
    Real.mul_rpow (div_pos hs (Real.sqrt_pos_of_pos hz0)).le (by positivity)]
  have hga := gaussian_pos hr
  have hg1 := gaussian_pos one_pos
  have hd₀ : 0 < Real.sqrt z / (2 * Real.pi) := by positivity
  field_simp [Real.rpow_pos_of_pos ha (1-r), Real.rpow_pos_of_pos hd₀ (1-r)]

private lemma saddle_location {z c : ℕ → ℝ} (hz : Tendsto z atTop atTop)
    (hc : ∀ᶠ n in atTop, z n ≤ c n ∧ c n ≤ z n + 1) :
    Tendsto (fun n => Real.sqrt (c n) / Real.sqrt (z n)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n => 1 + 1 / z n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hz.const_div_atTop 1)
  have h : Tendsto (fun n => c n / z n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.squeeze' hi ?_ ?_
    · filter_upwards [hc, hz.eventually (eventually_gt_atTop 0)] with n h hn
      exact (one_le_div hn).mpr h.1
    · filter_upwards [hc, hz.eventually (eventually_gt_atTop 0)] with n h hn
      rw (occs := .pos [1]) [← div_self hn.ne']
      rw [← add_div]
      exact div_le_div_of_nonneg_right h.2 hn.le
  rw [← Real.sqrt_one]
  refine h.sqrt.congr' ?_
  filter_upwards [hc, hz.eventually (eventually_gt_atTop 0)] with n h hn
  exact Real.sqrt_div (hn.le.trans h.1) _

private lemma ratio_limit {a r t : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : Tendsto r atTop (𝓝 b)) (hpos : ∀ n, 0 < a n ∧ 0 < r n ∧ 0 < t n)
    (hz : Tendsto (fun n => (t n)^(a n/r n)) atTop atTop) :
    Tendsto (fun n => (inverseKernel (a n) (r n) (t n)).re / mainTerm (a n) (r n) (t n)) atTop (𝓝 1) := by
  let z := fun n => (t n)^(a n/r n)
  have hz' : ∀ᶠ n in atTop, 2 ≤ z n := hz.eventually (eventually_ge_atTop 2)
  choose c hc using fun n => exists_saddle (le_max_left 2 (z n))
  have hc' : ∀ᶠ n in atTop, z n ≤ c n ∧ c n ≤ z n + 1 ∧ psi (c n) = Real.log (z n) := by
    filter_upwards [hz'] with n hn using by simpa only [max_eq_right hn] using hc n
  let s := fun n => Real.sqrt (c n)
  have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono' _ (hc'.mono fun _ h => h.1) hz)
  have hloc := saddle_location hz (hc'.mono fun _ h => ⟨h.1, h.2.1⟩)
  have h₀ : Tendsto (fun n => (s n / Real.sqrt (z n))^(1-r n)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hloc.rpow (tendsto_const_nhds.sub hr) (Or.inl one_ne_zero)
  have h₁ : Tendsto (fun n => mass 1 (s n)) atTop (𝓝 (gaussian 1)) :=
    mass_limit one_pos tendsto_const_nhds hs
  have h₂ : Tendsto (fun n => mass (r n) (s n)) atTop (𝓝 (gaussian b)) := mass_limit hb hr hs
  have h₃ : Tendsto (fun n => gaussian (r n)) atTop (𝓝 (gaussian b)) :=
    (tendsto_const_nhds.div hr hb.ne').sqrt
  have g₁ := gaussian_pos one_pos
  have g₂ := gaussian_pos hb
  have h₄ := Real.rpow_pos_of_pos g₁ b
  have h₅ := (h₀.mul (h₂.div (h₁.rpow hr (Or.inl g₁.ne')) h₄.ne')).div
    (h₃.div (tendsto_const_nhds.rpow hr (Or.inl g₁.ne')) h₄.ne') (div_pos g₂ h₄).ne'
  rw [one_mul, div_self (div_pos g₂ h₄).ne'] at h₅
  refine h₅.congr' ?_
  filter_upwards [hc', hz'] with n hc₀ hn
  have hcpos : 0 < c n := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hn.trans hc₀.1)
  exact (ratio_eq (hpos n).1 (hpos n).2.1 (hpos n).2.2 (z := z n) rfl (Real.sqrt_pos_of_pos hcpos)
    (by rw [Real.sq_sqrt hcpos.le]; exact hc₀.2.2)).symm

/-- The exact asymptotic of the inverse Mellin kernel in Section 3.  For a compact
set of positive pairs `(a,r)`, one threshold works for all of them, with no `RH4`
assumption. The kernel is real on the positive axis. -/
theorem uniform_compact {P : Set (ℝ × ℝ)} (hP : IsCompact P)
    (hpos : P ⊆ Ioi 0 ×ˢ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ p ∈ P, ∀ t ≥ T,
      |(inverseKernel p.1 p.2 t).re / mainTerm p.1 p.2 t - 1| < ε := by
  by_contra! h
  choose p hp t ht hbad using fun n : ℕ => h (n+1) (by positivity)
  obtain ⟨q,hq,φ,hφ,hlim⟩ := hP.tendsto_subseq hp
  have ha : 0 < q.1 := (hpos hq).1
  have hr : 0 < q.2 := (hpos hq).2
  have ht' : Tendsto (t ∘ φ) atTop atTop := by
    apply Tendsto.comp _ hφ.tendsto_atTop
    exact tendsto_atTop_mono (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (ht n))
      tendsto_natCast_atTop_atTop
  have hq' := div_pos ha hr
  have hz : Tendsto (fun n => t (φ n) ^ ((p (φ n)).1 / (p (φ n)).2)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (half_pos hq')).comp ht')
    filter_upwards [(hlim.fst_nhds.div hlim.snd_nhds hr.ne').eventually
      (Ioi_mem_nhds (half_lt_self hq'))] with n hn
    exact Real.rpow_le_rpow_of_exponent_le ((show (1:ℝ) ≤ (φ n:ℝ)+1 by simp).trans (ht (φ n))) (le_of_lt hn)
  have hratio := ratio_limit hr hlim.snd_nhds (fun n =>
    ⟨(hpos (hp (φ n))).1, (hpos (hp (φ n))).2, lt_of_lt_of_le (by positivity) (ht (φ n))⟩) hz
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hratio ε hε).exists
  rw [Real.dist_eq] at hn
  exact (hbad (φ n)).not_gt hn

end Fujii.SmallScaleSaddle
