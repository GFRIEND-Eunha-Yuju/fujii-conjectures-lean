import Fujii.EffectiveBetaResidue
import Fujii.ShiftRectangle
import Fujii.VerticalDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds

/-! The meromorphic order-one Mellin symbol on the displaced line of Lemma 2.1.
Two Gamma recurrences give an integrable majorant with an explicit constant. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Fujii.EffectiveMangoldt

/-- The continuation used when the contour crosses zero. -/
def continuedSymbol (a : ℝ) (s : ℂ) := Complex.Gamma (1 + s / (a:ℂ)) / s

theorem continuedSymbol_eq_mellinSymbol {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    continuedSymbol a s = mellinSymbol a 1 s := by
  have hS := Complex.ne_zero_of_re_pos hs
  have hA : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [continuedSymbol, add_comm, Complex.Gamma_add_one _ (div_ne_zero hS hA), mellinSymbol_one ha hs]
  field_simp

/-- The continued integrand before and after crossing the pole at zero. -/
def continuedIntegrand (a u y : ℝ) (s : ℂ) : ℂ :=
  -logDeriv chi4.LFunction (s + u) * continuedSymbol a s * Complex.exp (s * y)

theorem continuedIntegrand_eq_start {a : ℝ} (ha : 0 < a) (u y : ℝ) {s : ℂ} (hs : 0 < s.re) :
    continuedIntegrand a u y s = shiftedIntegrand a 1 u y s := by
  rw [continuedIntegrand, shiftedIntegrand, continuedSymbol_eq_mellinSymbol ha hs]

/-- The crossed Mellin pole really has coefficient `-β'(u)/β(u)` at both endpoints
and throughout the integration interval. -/
theorem residue_continuedIntegrand_zero (a : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    residue (continuedIntegrand a u y) 0 = -logDeriv chi4.LFunction (u:ℂ) := by
  have hn : chi4.LFunction (u:ℂ) ≠ 0 := by
    rcases hu.1.eq_or_lt with h | h
    · subst u; simp [beta_at_zero]
    · exact Complex.ne_zero_of_re_pos (beta_re_pos_of_real_pos h)
  have hc := (((analyticAt_beta (u:ℂ)).deriv.div (analyticAt_beta (u:ℂ)) hn).continuousAt.neg)
  have hL : ContinuousAt (fun z : ℂ ↦ -logDeriv chi4.LFunction (z+u)) 0 := by
    apply ContinuousAt.comp (g := fun z : ℂ ↦ -logDeriv chi4.LFunction z) (by rw [zero_add]; exact hc) (by fun_prop)
  have hG : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (1 + z/(a:ℂ))) 0 := by
    apply ContinuousAt.comp (g := Complex.Gamma) _ (by fun_prop)
    simp only [zero_div, add_zero]
    exact (Complex.differentiableAt_Gamma _ fun n hn' ↦ by apply_fun Complex.re at hn'; simp at hn'; linarith).continuousAt
  apply residue_eq_of_tendsto
  have H := ((hL.mul hG).mul (f := fun z : ℂ ↦ -logDeriv chi4.LFunction (z+u) * Complex.Gamma (1+z/(a:ℂ)))
    (g := fun z : ℂ ↦ Complex.exp (z*y)) (by fun_prop)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  change Tendsto _ _ (𝓝 ((-logDeriv chi4.LFunction (0+u) * Complex.Gamma (1+0/(a:ℂ))) * Complex.exp (0*y))) at H
  simp only [zero_div, zero_add, add_zero, Complex.Gamma_one, mul_one, zero_mul, Complex.exp_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  dsimp [continuedIntegrand, continuedSymbol]
  field_simp; ring

private lemma gamma_unit_chord {x : ℝ} (hlo : 1 ≤ x) (hhi : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
    (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo) (show (2-x)+(x-1) = 1 by ring)
  simpa only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one,
    show 2-x+(x-1)*2 = x by ring, show 2-x+(x-1)=1 by ring] using h

private lemma gamma_line_bounds {z : ℂ} (hl : 3/4 ≤ z.re) (hu : z.re ≤ 1) :
    ‖Complex.Gamma z‖ ≤ 4/3 ∧ |z.im|^2 * ‖Complex.Gamma z‖ ≤ 2 := by
  have hp : 0 < z.re := by linarith
  have hp' : 0 < (z+1).re := by simp; linarith
  have hg := gamma_unit_chord (x := z.re+1) (by linarith) (by linarith)
  have hb : ‖Complex.Gamma (z+1)‖ ≤ 1 := (norm_Gamma_le_real hp').trans (by simpa using hg)
  have hb' : ‖Complex.Gamma (z+1+1)‖ ≤ 2 := by
    apply (norm_Gamma_le_real (by simp; linarith)).trans
    simp only [Complex.add_re, Complex.one_re, Real.Gamma_add_one (show z.re+1 ≠ 0 by linarith)]
    exact (mul_le_of_le_one_right hp'.le hg).trans (by simp; linarith)
  rw [Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos hp), norm_mul] at hb
  rw [Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos hp'), Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos hp), norm_mul, norm_mul] at hb'
  constructor
  · linarith only [hb, mul_le_mul_of_nonneg_right (hl.trans (Complex.re_le_norm z)) (norm_nonneg (Complex.Gamma z))]
  · have hi : |z.im| ≤ ‖z+1‖ := by simpa using Complex.abs_im_le_norm (z+1)
    rw [sq, mul_assoc]
    apply le_trans _ hb'
    gcongr; exact Complex.abs_im_le_norm z

/-- Simultaneous small-height and large-height bounds on the continued Mellin factor. -/
theorem continuedSymbol_line_bounds {a u : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hu : u ∈ Icc (0:ℝ) 2) (t : ℝ) :
    let s := vertical (-u-1/2) t
    max (1/2) |t| * ‖continuedSymbol a s‖ ≤ 4/3 ∧ |t|^3 * ‖continuedSymbol a s‖ ≤ 4050 := by
  dsimp only
  let s := vertical (-u-1/2) t
  let z : ℂ := 1 + s / (a:ℂ)
  have ha₀ : 0 < a := by linarith
  have hzr : z.re = 1 + (-u-1/2)/a := by simp [z,s]
  have hzi : |z.im| = |t|/a := by simp [z,s,abs_div,abs_of_pos ha₀]
  have hz := gamma_line_bounds (z:=z) (by rw [hzr]; have : -(1/4:ℝ) ≤ (-u-1/2)/a := (le_div_iff₀ ha₀).mpr (by linarith [hu.2]); linarith)
    (by rw [hzr]; have := div_nonpos_of_nonpos_of_nonneg (show -u-1/2 ≤ 0 by linarith [hu.1]) ha₀.le; linarith)
  obtain ⟨hb, hb'⟩ := hz
  rw [hzi,div_pow] at hb'
  have hf : |t|^2 * ‖Complex.Gamma z‖ ≤ 4050 := by
    have := (div_le_iff₀ (sq_pos_of_pos ha₀)).mp (show |t|^2 * ‖Complex.Gamma z‖ / a^2 ≤ 2 by simpa [div_mul_eq_mul_div] using hb')
    nlinarith only [this, sq_le_sq' (show -(45:ℝ) ≤ a by linarith) ha']
  have hsn : 1/2 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    simp only [s,vertical_re, abs_of_nonpos (show -u-1/2 ≤ 0 by linarith [hu.1])] at this
    linarith [hu.1]
  have hti : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
  have hs : 0 < ‖s‖ := by linarith
  have he : ‖continuedSymbol a s‖ * ‖s‖ = ‖Complex.Gamma z‖ := by
    rw [continuedSymbol, norm_div, div_mul_cancel₀ _ hs.ne']
  change _ * ‖continuedSymbol a s‖ ≤ _ ∧ _ * ‖continuedSymbol a s‖ ≤ _
  constructor
  · calc _ ≤ ‖s‖ * ‖continuedSymbol a s‖ := mul_le_mul_of_nonneg_right (max_le hsn hti) (norm_nonneg _)
         _ = _ := (mul_comm ..).trans he
         _ ≤ _ := hb
  · calc _ = |t|^2 * (‖continuedSymbol a s‖ * |t|) := by ring
         _ ≤ |t|^2 * (‖continuedSymbol a s‖ * ‖s‖) := by gcongr
         _ ≤ _ := by rw [he]; exact hf

end Fujii.EffectiveMangoldt
