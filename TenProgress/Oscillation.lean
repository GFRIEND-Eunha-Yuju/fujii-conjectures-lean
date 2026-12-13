import TenProgress.Amplitude
import Fujii.ExponentialEndpointAssembly

/-! Compare the half-beta normalization of §2 to the *full*, two-sided
zero mass. Both the multiplicities and the factor of two are retained. -/
noncomputable section
open Complex
namespace Fujii.TenProgress
open EffectiveAssembly

/-- Uniform strict slack at sharpness ten. This is not a bound on the critical exponent's
oscillation relative to its own mean. -/
theorem oscillation_ten_le (hRH : RH4) (y : ℝ) :
    max (oscillation 10 y) 0 ≤ 0.75 * squareMean 10 := by
  have ha : (0:ℝ) < 10 := by norm_num
  have hw : oscillation 10 y = -(zeroWave 10 1 (1/2) y).re := by
    unfold EffectiveAssembly.oscillation zeroWave
    congr 2
    apply tsum_congr
    intro ρ
    have hρ : vertical (1/2) ρ.val.im = ρ.val :=
      Complex.ext (by rw [vertical_re, re_stripZero hRH]) (by simp)
    rw [hρ, mellinSymbol_one ha ρ.property.1]
  have hb : squareMean 10 = (mellinSymbol 10 1 (1/2)).re / 2 := by
    have haxis := symbol_axis_re ha (by norm_num : (0 : ℝ) < 1 / 2) 1
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Real.rpow_one] at haxis
    rw [squareMean_eq_gamma_div ha, haxis]
    simp only [div_div, mul_comm (10:ℝ) 2]
  have hp := mellinSymbol_center_re_pos ha 1
  have hw' := neg_zeroWave_re_le_amplitude hRH ha (by norm_num : (0:ℝ)<1/2) one_pos y
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hw'
  have ha' := mul_le_mul_of_nonneg_left (amplitude_ten_lt hRH).le hp.le
  rw [hw,hb]
  exact max_le (by linarith only [hw', ha']) (by linarith only [hp])

end Fujii.TenProgress
