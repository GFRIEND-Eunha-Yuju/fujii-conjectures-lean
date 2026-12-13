import Fujii.FractionalSmallScaleMoments
import Fujii.FractionalLaplaceKernel

/-! The centered, scaled inversion integral has positive real mass uniformly
for orders in a compact positive interval. Multiplication by a character
at another argument preserves its absolute majorant on the very same line. -/
noncomputable section
open Set MeasureTheory Complex
namespace Fujii.SmallScaleSaddle

/-- Scaled integrand on the line `c = s²`, after removing the drift. -/
def wave (r s u : ℝ) : ℂ := Complex.exp ((r:ℂ) * centered (s^2) (s*u))

private def envelope (k u : ℝ) : ℝ := Real.exp k * Real.exp (-k * |u|)

private theorem wave_norm_le {m r s : ℝ} (hm : 0 < m) (hr : m ≤ r) (hs : 1 ≤ s) (u : ℝ) :
    ‖wave r s u‖ ≤ envelope (m * decayConstant) u := by
  have hs' : 0 < s := by linarith
  have hdc := decayConstant_pos
  have hden : 0 < s^2+|s*u| := add_pos_of_pos_of_nonneg (sq_pos_of_pos hs') (abs_nonneg _)
  have hQ : |u|-1 ≤ (s*u)^2/(s^2+|s*u|) := by
    calc
      _ ≤ u^2/(1+|u|) := by
        apply (le_div_iff₀ (show 0 < 1+|u| by positivity)).mpr
        nlinarith only [sq_abs u]
      _ = (s*u)^2/(s^2*(1+|u|)) := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) hden
        rw [abs_mul, abs_of_pos hs', mul_add, mul_one]
        have : s ≤ s^2 := by nlinarith only [mul_nonneg hs'.le (sub_nonneg.mpr hs)]
        linarith only [mul_le_mul_of_nonneg_right this (abs_nonneg u)]
  have hre := mul_le_mul_of_nonneg_left (centered_re_upper (sq_pos_of_pos hs') (s*u)) (hm.le.trans hr)
  have h1 := mul_le_mul_of_nonneg_left hQ (mul_pos hm hdc).le
  have h2 := mul_le_mul_of_nonneg_right hr (show 0 ≤ decayConstant*((s*u)^2/(s^2+|s*u|)) by positivity)
  rw [wave, Complex.norm_exp, envelope, ← Real.exp_add]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply Real.exp_le_exp.mpr
  rw [mul_div_assoc] at hre
  linarith only [hre, h1, h2]

private theorem envelope_integral_pos {k : ℝ} (hk : 0 < k) : 0 < ∫ u, envelope k u := by
  unfold envelope; rw [integral_const_mul, integral_comp_abs (f := fun v => Real.exp (-k*v)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]; simp; positivity

private theorem envelope_integrable {k : ℝ} (hk : 0 < k) : Integrable (envelope k) := by
  by_contra hn; exact (envelope_integral_pos hk).ne' (integral_undef hn)

set_option maxHeartbeats 500000 in
private theorem envelope_moment_integrable {k : ℝ} (hk : 0 < k) :
    Integrable (fun u => envelope k u * |u|^6) := by
  by_contra hn
  have hzero : (∫ u : ℝ, envelope k u * |u|^6) = 0 := integral_undef hn
  have he (u : ℝ) : envelope k u * |u|^6 = Real.exp k * (|u|^6 * Real.exp (-k * |u|)) := by unfold envelope; ring
  rw [show (fun u : ℝ => envelope k u * |u|^6) = (fun u => Real.exp k * (|u|^6 * Real.exp (-k * |u|))) from funext he] at hzero
  rw [integral_const_mul, integral_comp_abs (f := fun v : ℝ => v^6 * Real.exp (-k*v))] at hzero
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 6) one_pos (by norm_num) hk
  norm_num only [Real.rpow_one, Real.rpow_ofNat, div_one, one_div_one, mul_one, reduceCtorEq] at h
  rw [h] at hzero
  exact (show 0 < Real.exp k * (2 * (k ^ (-7:ℝ) * Real.Gamma 7)) by
    have := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 7); positivity).ne' hzero

private lemma wave_integrable {m r s : ℝ} (hm : 0 < m) (hr : m ≤ r) (hs : 1 ≤ s) :
    Integrable (wave r s) := by
  have hs' : 0 < s := by linarith
  have hC : Continuous (centered (s^2)) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_integral_levyIntegrand one_pos (sq_pos_of_pos hs') t).continuousAt
  have hw : Continuous (wave r s) := by unfold wave; fun_prop
  exact (envelope_integrable (mul_pos hm decayConstant_pos)).mono' hw.aestronglyMeasurable (.of_forall (wave_norm_le hm hr hs))

private theorem wave_re_error {m R r s : ℝ} (hm : 0 < m) (hr : r ∈ Icc m R) (hs : 1 ≤ s) (u : ℝ) :
    ‖wave r s u‖ - (wave r s u).re ≤ (R^2/(2*s^2)) * (envelope (m*decayConstant) u * |u|^6) := by
  have hs' : 0 < s := by linarith
  have hr' := hm.trans_le hr.1
  let q := r * (centered (s^2) (s*u)).im
  have hq : |q| ≤ R * (|u|^3/s) := by
    dsimp [q]; rw [abs_mul, abs_of_pos hr']
    exact mul_le_mul hr.2 (centered_im_bound hs u) (abs_nonneg _) (hr'.le.trans hr.2)
  have hsq : q^2 ≤ (R*(|u|^3/s))^2 := (sq_abs q) ▸ pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hw : (wave r s u).re = ‖wave r s u‖ * Real.cos q := by
    simp only [wave, q, Complex.exp_re, Complex.norm_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  calc
    _ = ‖wave r s u‖ * (1-Real.cos q) := by rw [hw]; ring
    _ ≤ envelope (m*decayConstant) u * ((R*(|u|^3/s))^2/2) := by
      exact mul_le_mul (wave_norm_le hm hr.1 hs u) (by linarith only [Real.one_sub_sq_div_two_le_cos (x := q), hsq])
        (sub_nonneg.mpr (Real.cos_le_one _)) (by unfold envelope; positivity)
    _ = _ := by ring

private theorem wave_norm_mass_lower {m R r s : ℝ} (hm : 0 < m) (hr : r ∈ Icc m R) (hs : 1 ≤ s) :
    2*Real.exp (-6*R) ≤ ∫ u, ‖wave r s u‖ := by
  have hr' := hm.trans_le hr.1
  calc
    _ = ∫ _ in Ioc (-1:ℝ) 1, Real.exp (-6*R) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    _ ≤ ∫ u in Ioc (-1:ℝ) 1, ‖wave r s u‖ := by
      apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) (wave_integrable hm hr.1 hs).norm.integrableOn measurableSet_Ioc
      intro u hu
      have hu' : u^2 ≤ 1 := by nlinarith only [mul_nonneg (show 0 ≤ u+1 by linarith [hu.1]) (sub_nonneg.mpr hu.2)]
      rw [wave, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (centered_re_lower hs u) hr'.le,
        mul_le_mul_of_nonneg_left hu' hr'.le, hr.2]
    _ ≤ _ := setIntegral_le_integral (wave_integrable hm hr.1 hs).norm (.of_forall fun _ => norm_nonneg _)

/-- Uniform positive mass at the saddle, and absolute mass for any Fourier phase. -/
theorem wave_mass_bounds {m R : ℝ} (hm : 0 < m) :
    ∃ L > 0, ∃ U > 0, ∃ S ≥ (1:ℝ), ∀ r ∈ Icc m R, ∀ s ≥ S,
      L ≤ (∫ u, wave r s u).re ∧ (∫ u, ‖wave r s u‖) ≤ U := by
  let k := m*decayConstant
  have hk : 0 < k := mul_pos hm decayConstant_pos
  let L := Real.exp (-6*R)
  have hL : 0 < L := Real.exp_pos _
  let H := ∫ u : ℝ, envelope k u * |u|^6
  have hH : 0 ≤ H := integral_nonneg fun u => by unfold envelope; positivity
  let S := max 1 (R^2 * H / L)
  refine ⟨L, hL, ∫ u, envelope k u, envelope_integral_pos hk, S, le_max_left .., ?_⟩
  intro r hr s hs
  have hs1 : 1 ≤ s := (le_max_left ..).trans hs
  have hs' : 0 < s := by linarith
  have hW := wave_integrable hm hr.1 hs1
  have hbudget : R^2/(2*s^2)*H ≤ L := by
    have h := (div_le_iff₀ hL).mp ((le_max_right ..).trans hs : R^2*H/L ≤ s)
    have hss : s ≤ 2*s^2 := by nlinarith only [mul_nonneg hs'.le (sub_nonneg.mpr hs1), hs'.le]
    calc _ = R^2*H/(2*s^2) := by ring
         _ ≤ L := (div_le_iff₀ (by positivity)).mpr (h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hss hL.le))
  have herr : (∫ u, ‖wave r s u‖) - (∫ u, wave r s u).re ≤ R^2/(2*s^2)*H := by
    have hire : (∫ u, (wave r s u).re) = (∫ u, wave r s u).re := integral_re hW
    have hIr : Integrable (fun u => (wave r s u).re) := hW.re
    rw [← hire, ← integral_sub hW.norm hIr]
    calc _ ≤ ∫ u, R^2/(2*s^2) * (envelope k u * |u|^6) := integral_mono (hW.norm.sub hW.re)
              ((envelope_moment_integrable hk).const_mul _) (wave_re_error hm hr hs1)
         _ = _ := integral_const_mul ..
  refine ⟨?_, integral_mono hW.norm (envelope_integrable hk) (wave_norm_le hm hr.1 hs1)⟩
  have hlow : 2*L ≤ ∫ u, ‖wave r s u‖ := wave_norm_mass_lower hm hr hs1
  linarith only [herr, hbudget, hlow]

end Fujii.SmallScaleSaddle
