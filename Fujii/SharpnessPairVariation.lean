import Fujii.SharpnessFinePairs
import Fujii.EffectiveZeroSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Ordinate variation of the normalized Gamma pair and its common phase. -/
noncomputable section
open Set Complex
namespace Fujii.SharpnessFine.PairBounds

/-- The common unit phase used in `signedGammaPair`. -/
def phase (x : ℝ) : ℂ := Complex.exp (I * (x : ℂ))

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phase_sub_le (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  have h := phase_add y (x-y)
  rw [add_sub_cancel y x] at h
  rw [h, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A normalized Gamma pair has norm at most four on the entire real axis. -/
theorem norm_pairGamma_le_four {a : ℝ} (ha : 0 < a) (t : ℝ) : ‖pairGamma a t‖ ≤ 4 := by
  let s := 1 / (2*a)
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : (vertical (1/2) t / (a : ℂ)).re = s := by simp [s]; ring
  have h := norm_Gamma_le_real (hr.symm ▸ hs)
  rw [hr] at h
  change ‖4 * Complex.Gamma (vertical (1/2) t / (a:ℂ)) / (Real.Gamma s : ℂ)‖ ≤ 4
  rw [norm_div, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hs)]
  exact (div_le_iff₀ (Real.Gamma_pos_of_pos hs)).mpr (by linarith only [h])

theorem gamma_ge_one {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) : 1 ≤ Real.Gamma s := by
  simpa using Real.Gamma_strictAntiOn_Ioc.antitoneOn (show s ∈ Ioc 0 1 from ⟨hs,hu⟩)
    (show (1:ℝ) ∈ Ioc 0 1 by norm_num) hu

/-- The pinned bound for the scaled derivative gives a Lipschitz bound on the catalog strip. -/
theorem pairGamma_sub_le {a t v : ℝ} (ha : 20 ≤ a) (hb : a ≤ 21) (ht : 4 ≤ t) (hv : 4 ≤ v) :
    ‖pairGamma a t - pairGamma a v‖ ≤ 14 * |t-v| := by
  let s (x : ℝ) := vertical (1/2) x
  let f (x : ℝ) := EffectiveMangoldt.continuedSymbol a (s x)
  let d (x : ℝ) := deriv (EffectiveMangoldt.continuedSymbol a) (s x) * I
  have hA : 0 < a := by linarith
  have hs (x : ℝ) : s x ≠ 0 := Complex.ne_zero_of_re_pos (by norm_num [s])
  have hstrip (x : ℝ) : -(3/20) ≤ (s x / (a:ℂ)).re ∧ (s x / (a:ℂ)).re ≤ 1/20 := by
    simp only [s, Complex.div_ofReal_re, vertical_re]
    constructor
    · exact (le_div_iff₀ hA).mpr (by linarith)
    · exact (div_le_iff₀ hA).mpr (by linarith)
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    have h := (EffectiveMangoldt.continuedSymbol_deriv_recurrence (a:=a) (hs x)
      (by linarith [(hstrip x).1])).1.hasDerivAt
    have hz := (((hasDerivAt_id (x:ℂ)).mul_const I).const_add ((1/2:ℝ):ℂ))
    simpa [f,d,s,vertical,Function.comp_def] using (h.comp (x:ℂ) hz).comp_ofReal
  have hbound (x : ℝ) (hx : 4 ≤ x) : ‖d x‖ ≤ 5/32 := by
    have hn := EffectiveMangoldt.continuedSymbol_scaled_deriv_le (hs x) (hstrip x).1 (hstrip x).2
    rw [norm_mul, norm_pow] at hn
    have hi : 4 ≤ ‖s x‖ := hx.trans <| (le_abs_self x).trans (by simpa [s] using Complex.abs_im_le_norm (s x))
    have h16 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hi 2)
      (norm_nonneg (deriv (EffectiveMangoldt.continuedSymbol a) (s x)))
    simp only [d, norm_mul, norm_I, mul_one]
    linarith only [hn,h16]
  have hf := (convex_Ici (4:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hd x).hasDerivWithinAt) hbound hv ht
  let G := Real.Gamma (1/(2*a))
  have hG : 1 ≤ G := gamma_ge_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hpos : 0 < G := zero_lt_one.trans_le hG
  have he (x : ℝ) : pairGamma a x = (4 * a / G : ℝ) * f x := by
    simp only [f, EffectiveMangoldt.continuedSymbol, pairGamma, G, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, s, add_comm (1:ℂ), Complex.Gamma_add_one _ (div_ne_zero (hs x) (ofReal_ne_zero.mpr hA.ne'))]
    have hx : vertical (1/2) x ≠ 0 := hs x
    have hg : (Real.Gamma (1/(2*a)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    field_simp [hx, hA.ne', hg]
  rw [he, he, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4*a/G)]
  have hc : 4*a/G ≤ 84 := (div_le_iff₀ hpos).mpr (by linarith)
  have h := mul_le_mul hc hf (norm_nonneg _) (by norm_num)
  simp only [Real.norm_eq_abs] at h
  linarith only [h, abs_nonneg (t-v)]

/-- Perturb the coefficient and its angle independently inside the same signed product. -/
theorem signed_sub_le {a t v θ y : ℝ} (ha : 20 ≤ a) (hb : a ≤ 21) (ht : 4 ≤ t) (hv : 4 ≤ v) :
    |signedGammaPair a y t - (-(pairGamma a v * phase θ).re)| ≤
      14 * |t-v| + 4 * |t*y-θ| := by
  let A := pairGamma a t
  let B := pairGamma a v
  have h : A*phase (t*y)-B*phase θ = (A-B)*phase (t*y)+B*(phase (t*y)-phase θ) := by ring
  change |-(A*phase (t*y)).re - -(B*phase θ).re| ≤ _
  rw [show -(A*phase (t*y)).re - -(B*phase θ).re = -(A*phase (t*y)-B*phase θ).re by simp; ring, abs_neg]
  apply (Complex.abs_re_le_norm _).trans
  rw [h]
  apply (norm_add_le ..).trans
  simp only [norm_mul, norm_phase, mul_one]
  exact add_le_add (pairGamma_sub_le ha hb ht hv) (mul_le_mul (norm_pairGamma_le_four (by linarith) v)
    (phase_sub_le _ _) (norm_nonneg _) (by norm_num))

end Fujii.SharpnessFine.PairBounds
