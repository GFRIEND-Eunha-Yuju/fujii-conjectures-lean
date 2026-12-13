import Fujii.RaceMultiplierInversion
import Fujii.EffectiveBetaLine
import Fujii.ContourBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Mellin integrals for the local tangency on the iterated slice

The contour uses `s = d + it`, with `d > 1`. Multiplication by `s`, `s²`,
and the normalized holomorphic `logGamma s` gives the three derivatives
used in the interval calculation. All integrals here use the full prime series.
-/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace Fujii.Tangency

/-- Mellin integrand with a weight on the vertical line. `y` is the log scale. -/
def term (d r y : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  w t * mellinSymbol 1 r (vertical d t) * racePrimeFourier d t * Complex.exp (vertical d t*y)

/-- Unnormalized inverse transform, with angular frequency `t`. -/
def line (d r y : ℝ) (w : ℝ → ℂ) : ℂ :=
  (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, term d r y w t

private lemma vcont (d : ℝ) : Continuous (vertical d) := by unfold vertical; fun_prop

private lemma vbound {d : ℝ} (hd : 1 < d) (t : ℝ) : ‖vertical d t‖ ≤ (d+1)*(1+|t|) := by
  calc
    ‖vertical d t‖ ≤ ‖(d:ℂ)‖ + ‖(t:ℂ)*I‖ := norm_add_le ..
    _ = d+|t| := by simp [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hd)]
    _ ≤ _ := by nlinarith only [mul_nonneg (zero_lt_one.trans hd).le (abs_nonneg t)]

private lemma prime_bound {d : ℝ} (hd : 1 < d) : ∃ A ≥ 0, ∀ t, ‖racePrimeFourier d t‖ ≤ A := by
  let f : ℕ → ℂ := fun n ↦ (primeCoeff n : ℂ)
  have hs (t : ℝ) : LSeriesSummable f (vertical d t) := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 1) (by simpa using hd)
    exact ⟨1, fun n _ ↦ by simpa [f] using abs_primeCoeff_le n⟩
  refine ⟨∑' n, ‖LSeries.term f (vertical d 0) n‖, tsum_nonneg (fun _ ↦ norm_nonneg _), fun t ↦ ?_⟩
  exact (norm_tsum_le_tsum_norm (hs t).norm).trans_eq (tsum_congr fun n ↦ by
    simp only [LSeries.norm_term_eq, vertical_re])

private lemma continuous_term {d : ℝ} (hd : 1 < d) (r y : ℝ) {w : ℝ → ℂ} (hw : Continuous w) :
    Continuous (term d r y w) := by
  have hM := (analyticOnNhd_mellinSymbol one_pos r).continuousOn.comp_continuous (vcont d)
    (fun t ↦ show vertical d t ∈ rightHalfPlane by simpa [rightHalfPlane] using zero_lt_one.trans hd)
  exact ((hw.mul hM).mul (continuous_racePrimeFourier hd)).mul (((vcont d).mul continuous_const).cexp)

private lemma quadratic_majorant {d l u : ℝ} (hd : 1 < d) (hl : 0 < l) (Y : ℝ)
    {w : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ t, ‖w t‖ ≤ B*(1+|t|)^2) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ r ∈ Icc l u, ∀ y ≤ Y, ∀ t, ‖term d r y w t‖ ≤ g t := by
  obtain ⟨A,hA,ha⟩ := prime_bound hd
  obtain ⟨C,hC,hc⟩ := mellinSymbol_polyBound_box (a₁:=1) (r₁:=u) (b:=d) one_pos hl (zero_lt_one.trans hd) 4
  refine ⟨fun t ↦ (B*C*A*Real.exp (d*Y)) * (1+‖t‖)^(-(2:ℝ)),
    (integrable_one_add_norm (E:=ℝ) (r:=(2:ℝ)) (by norm_num)).const_mul _, ?_⟩
  intro r hr y hy t
  have hsym := hc 1 (by simp) r hr d (by simp) t
  have he : ‖Complex.exp (vertical d t*y)‖ ≤ Real.exp (d*Y) := by
    simp [Complex.norm_exp, Real.exp_le_exp, mul_le_mul_of_nonneg_left hy (zero_lt_one.trans hd).le]
  calc
    ‖term d r y w t‖ = ‖w t‖ * ‖mellinSymbol 1 r (vertical d t)‖ * ‖racePrimeFourier d t‖ *
        ‖Complex.exp (vertical d t*y)‖ := by simp [term]
    _ ≤ (B*(1+|t|)^2)*(C/(1+|t|)^4)*A*Real.exp (d*Y) :=
      mul_le_mul (mul_le_mul (mul_le_mul (hw t) hsym (norm_nonneg _) (by positivity))
        (ha t) (norm_nonneg _) (by positivity)) he (norm_nonneg _) (by positivity)
    _ = _ := by
      dsimp only
      rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two]
      field_simp [show 1+|t| ≠ 0 by positivity]

/-- Absolute convergence for every continuous line weight of at most quadratic growth. -/
theorem term_integrable {d r : ℝ} (hd : 1 < d) (hr : 0 < r) (y : ℝ)
    {w : ℝ → ℂ} (hw : Continuous w) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, ‖w t‖ ≤ B*(1+|t|)^2) :
    Integrable (term d r y w) := by
  obtain ⟨g,hg,h⟩ := quadratic_majorant (u:=r) hd hr y hB hb
  exact hg.mono' (continuous_term hd r y hw).aestronglyMeasurable
    (.of_forall (h r (by simp) y le_rfl))

private lemma logweight_cont {d : ℝ} (hd : 1 < d) : Continuous (fun t ↦ logGamma (vertical d t)) :=
  continuousOn_logGamma.comp_continuous (vcont d)
    (fun t ↦ by simpa [rightHalfPlane] using zero_lt_one.trans hd)

/-- An explicit bound for the branch itself. Integrate digamma along the segment from 1 to `z`. -/
theorem norm_logGamma_le {z : ℂ} (hz : 1 ≤ z.re) :
    ‖logGamma z‖ ≤ ‖z-1‖ + ‖z-1‖^2 := by
  let p (u : ℝ) : ℂ := 1 + (u:ℂ)*(z-1)
  let D (u : ℝ) := digamma (p u) * (z-1)
  have hp {u : ℝ} (hu : 0 ≤ u) : 1 ≤ (p u).re := by
    simp [p]; nlinarith only [mul_nonneg hu (sub_nonneg.mpr hz)]
  have hd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun u ↦ logGamma (p u)) (D u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have h := (hasDerivAt_logGamma_digamma (zero_lt_one.trans_le (hp hu.1))).comp (u:ℂ)
      (((hasDerivAt_id (u:ℂ)).mul_const (z-1)).const_add 1)
    simpa [p,D,Function.comp_def,mul_comm] using h.comp_ofReal
  have hc : ContinuousOn D (uIcc (0:ℝ) 1) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hpos := zero_lt_one.trans_le (hp hu.1)
    have hψ : ContinuousAt digamma (p u) := by
      apply (analyticOnNhd_logGamma _ hpos).deriv.continuousAt.congr_of_eventuallyEq
      filter_upwards [isOpen_rightHalfPlane.mem_nhds hpos] with s hs
      exact (hasDerivAt_logGamma_digamma hs).deriv.symm
    exact ((hψ.comp (show ContinuousAt p u by dsimp [p]; fun_prop)).mul continuousAt_const).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hb := intervalIntegral.norm_integral_le_of_norm_le (f:=D) (μ:=volume) zero_le_one
    (g:=fun u : ℝ ↦ (1+2*u*‖z-1‖)*‖z-1‖) (.of_forall fun u hu ↦ by
      have hψ := EffectiveMangoldt.norm_digamma_le_euler_add (hp hu.1.le)
      simp only [p,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.1] at hψ
      dsimp only [D]; rw [norm_mul]; gcongr
      linarith only [hψ,Real.eulerMascheroniConstant_lt_two_thirds])
    (by apply Continuous.intervalIntegrable; fun_prop)
  have hpoly := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u : ℝ ↦ u*‖z-1‖+u^2*‖z-1‖^2)
    (f':=fun u : ℝ ↦ (1+2*u*‖z-1‖)*‖z-1‖) (a:=0) (b:=1) (fun u _ ↦ by
      convert ((hasDerivAt_id u).mul_const ‖z-1‖).add (((hasDerivAt_id u).pow 2).mul_const (‖z-1‖^2)) using 1
      · rfl
      · simp; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [hi,hpoly] at hb
  simpa [p] using hb

/-- Common weight majorant used on the lines 2, 3, 4 and 16 by the interval calculation. -/
theorem norm_logGamma_vertical_le {d : ℝ} (hd : 1 ≤ d) (t : ℝ) :
    ‖logGamma (vertical d t)‖ ≤ (1+d+|t|)^2 := by
  have h := norm_logGamma_le (z:=vertical d t) (by simpa using hd)
  have hA : ‖vertical d t-1‖ ≤ d-1+|t| := by
    rw [show vertical d t-1 = ((d-1:ℝ):ℂ)+(t:ℂ)*I by simp [vertical]; ring]
    simpa only [norm_mul,Complex.norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hd)] using norm_add_le (((d-1:ℝ):ℂ)) ((t:ℂ)*I)
  have hB : ‖vertical d t-1‖^2 ≤ (d-1+|t|)^2 := by gcongr
  linarith only [h,hA,hB,hd,abs_nonneg t]

theorem logGamma_quadratic {d : ℝ} (hd : 1 < d) :
    ∃ B ≥ 0, ∀ t, ‖logGamma (vertical d t)‖ ≤ B*(1+|t|)^2 := by
  refine ⟨(1+d)^2,sq_nonneg _,fun t ↦ (norm_logGamma_vertical_le hd.le t).trans ?_⟩
  rw [← mul_pow]; gcongr; nlinarith only [mul_nonneg (zero_lt_one.trans hd).le (abs_nonneg t)]

/-- For unit weight the unnormalized integral is exactly the paper's signed prime sum. -/
theorem line_one_eq_race {d r : ℝ} (hd : 1 < d) (hr : 0 < r) (y : ℝ) :
    line d r y (fun _ ↦ 1) = (fractionalRace 1 r (Real.exp y) : ℂ) := by
  let K : ℂ := (Real.exp (d*y) : ℂ) * mellinSymbol 1 r d
  have haxis : (((mellinSymbol 1 r d).re : ℝ) : ℂ) = mellinSymbol 1 r d := by
    rw [mellinSymbol_real one_pos (zero_lt_one.trans hd)]; simp
  have he (t : ℝ) : Complex.exp (vertical d t*y) = (Real.exp (d*y) : ℂ) * raceCharacter t y := by
    rw [vertical, add_mul, Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_mul, raceCharacter]
    congr 2; ring
  have ht (t : ℝ) : term d r y (fun _ ↦ 1) t = K * (raceFourierData 1 r d t * raceCharacter t y) := by
    simp only [term, one_mul, he, raceFourierData, K]; field_simp [mellinSymbol_ne_zero]
  rw [line]; simp_rw [ht]; rw [integral_const_mul]
  change _ = _
  calc _ = K * raceFourierValue (raceFourierData 1 r d) y := by simp only [raceFourierValue,Complex.real_smul]; ring
       _ = _ := by
         rw [raceFourierValue_eq_raceLineProfile one_pos hr hd, raceLineProfile, Complex.ofReal_div,
           Complex.ofReal_mul, haxis, Real.exp_neg, Complex.ofReal_inv]
         dsimp [K]; field_simp [mellinSymbol_ne_zero, (Real.exp_pos (d*y)).ne']

private lemma one_weight (t : ℝ) : ‖(1:ℂ)‖ ≤ 1*(1+|t|)^2 := by
  rw [norm_one,one_mul]; nlinarith [sq_nonneg |t|,abs_nonneg t]

private lemma first_weight {d : ℝ} (hd : 1 < d) (t : ℝ) :
    ‖vertical d t‖ ≤ (d+1)*(1+|t|)^2 := by
  apply (vbound hd t).trans
  gcongr; nlinarith only [sq_nonneg |t|,abs_nonneg t]

private lemma second_weight {d : ℝ} (hd : 1 < d) (t : ℝ) :
    ‖vertical d t ^ 2‖ ≤ (d+1)^2*(1+|t|)^2 := by
  rw [norm_pow,← mul_pow]; gcongr; exact vbound hd t

private lemma scale_step {d r : ℝ} (hd : 1 < d) (hr : 0 < r) (y : ℝ)
    {w q : ℝ → ℂ} (hw : Continuous w) (hq : Continuous q) (heq : ∀ t, q t = w t * vertical d t)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : ∀ t, ‖w t‖ ≤ A*(1+|t|)^2)
    (h1 : ∀ t, ‖q t‖ ≤ B*(1+|t|)^2) :
    HasDerivAt (fun v ↦ line d r v w) (line d r y q) y := by
  obtain ⟨g,hg,h⟩ := quadratic_majorant (u:=r) hd hr (y+1) hB h1
  have D := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=fun v t ↦ term d r v w t) (F':=fun v t ↦ term d r v q t) (bound:=g)
    (Iio_mem_nhds (show y < y+1 by linarith))
    (.of_forall fun v ↦ (continuous_term hd r v hw).aestronglyMeasurable)
    (term_integrable hd hr y hw hA h0) (continuous_term hd r y hq).aestronglyMeasurable
    (.of_forall fun t v hv ↦ h r (by simp) v (le_of_lt hv) t) hg (.of_forall fun t v _ ↦ by
      have H := (((hasDerivAt_id (v:ℂ)).const_mul (vertical d t)).cexp.comp_ofReal).const_mul
        (w t * mellinSymbol 1 r (vertical d t) * racePrimeFourier d t)
      simpa [term,heq,mul_comm,mul_left_comm,mul_assoc] using H)
  exact D.2.const_smul (1/(2*Real.pi):ℝ)

/-- First log-scale derivative of the full race. -/
theorem hasDerivAt_logScale {d r : ℝ} (hd : 1 < d) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun v ↦ fractionalRace 1 r (Real.exp v)) (line d r y (vertical d)).re y := by
  have D := scale_step hd hr y (w:=fun _ ↦ 1) continuous_const (vcont d) (by simp)
    zero_le_one (show 0 ≤ d+1 by linarith) one_weight (first_weight hd)
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y D
  exact H.congr_of_eventuallyEq (.of_forall fun v ↦ by simp [line_one_eq_race hd hr])

/-- Second log-scale derivative, with the first derivative taken on the real prime race. -/
theorem hasDerivAt_logScale_deriv {d r : ℝ} (hd : 1 < d) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (deriv (fun v ↦ fractionalRace 1 r (Real.exp v)))
      (line d r y (fun t ↦ vertical d t ^ 2)).re y := by
  have D := scale_step hd hr y (w:=vertical d) (vcont d) ((vcont d).pow 2) (by simp [pow_two])
    (show 0 ≤ d+1 by linarith) (sq_nonneg _) (first_weight hd) (second_weight hd)
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y D
  exact H.congr_of_eventuallyEq (.of_forall fun v ↦ (hasDerivAt_logScale hd hr v).deriv)

/-- Order derivative. The same holomorphic logarithm is used in the symbol and as the weight. -/
theorem hasDerivAt_order {d r : ℝ} (hd : 1 < d) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun q ↦ fractionalRace 1 q (Real.exp y))
      (line d r y (fun t ↦ logGamma (vertical d t))).re r := by
  obtain ⟨B,hB,hb⟩ := logGamma_quadratic hd
  obtain ⟨g,hg,h⟩ := quadratic_majorant (u:=r+1) hd (half_pos hr) y hB hb
  have D := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=fun q t ↦ term d q y (fun _ ↦ 1) t) (F':=fun q t ↦ term d q y (fun t ↦ logGamma (vertical d t)) t)
    (bound:=g) (Ioo_mem_nhds (half_lt_self hr) (show r < r+1 by linarith))
    (.of_forall fun q ↦ (continuous_term hd q y continuous_const).aestronglyMeasurable)
    (term_integrable hd hr y continuous_const zero_le_one one_weight)
    (continuous_term hd r y (logweight_cont hd)).aestronglyMeasurable
    (.of_forall fun t q hq ↦ h q ⟨hq.1.le,hq.2.le⟩ y le_rfl t) hg (.of_forall fun t q _ ↦ by
      have H := ((((hasDerivAt_id (q:ℂ)).mul_const (logGamma (vertical d t))).cexp.comp_ofReal).mul_const
        (racePrimeFourier d t)).mul_const (Complex.exp (vertical d t*y))
      simpa [term,mellinSymbol,mul_comm,mul_left_comm,mul_assoc] using H)
  have D' : HasDerivAt (fun q ↦ line d q y (fun _ ↦ 1))
      (line d r y (fun t ↦ logGamma (vertical d t))) r := D.2.const_smul (1/(2*Real.pi):ℝ)
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r D'
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with q hq
  simp [line_one_eq_race hd hq]

/-- Return to the positive scale used in §4. -/
theorem hasDerivAt_scale {d r X : ℝ} (hd : 1 < d) (hr : 0 < r) (hX : 0 < X) :
    HasDerivAt (fractionalRace 1 r) ((line d r (Real.log X) (vertical d)).re / X) X := by
  have h := (hasDerivAt_logScale hd hr (Real.log X)).comp X (Real.hasDerivAt_log hX.ne')
  rw [div_eq_mul_inv]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hX] with Z hZ
  simp [Real.exp_log (mem_Ioi.mp hZ)]

/-- `S''(X) = (F''(log X) - F'(log X))/X²` off the critical point as well. -/
theorem hasDerivAt_scale_deriv {d r X : ℝ} (hd : 1 < d) (hr : 0 < r) (hX : 0 < X) :
    HasDerivAt (deriv (fractionalRace 1 r))
      (((line d r (Real.log X) (fun t ↦ vertical d t ^ 2)).re -
        (line d r (Real.log X) (vertical d)).re) / X^2) X := by
  let G := fun v ↦ fractionalRace 1 r (Real.exp v)
  have h := ((hasDerivAt_logScale_deriv hd hr (Real.log X)).comp X (Real.hasDerivAt_log hX.ne')).div
    (hasDerivAt_id X) hX.ne'
  have hv : deriv G (Real.log X) = (line d r (Real.log X) (vertical d)).re := (hasDerivAt_logScale hd hr _).deriv
  convert h.congr_of_eventuallyEq (f₁:=deriv (fractionalRace 1 r)) (by
    filter_upwards [Ioi_mem_nhds hX] with Z hZ
    change deriv (fractionalRace 1 r) Z = deriv G (Real.log Z) / Z
    rw [(hasDerivAt_scale hd hr hZ).deriv,(hasDerivAt_logScale hd hr _).deriv]) using 1
  change _ = (_ * X⁻¹ * X - deriv G (Real.log X)*1) / X^2
  rw [hv, mul_one, mul_assoc, inv_mul_cancel₀ hX.ne',mul_one]

end Fujii.Tangency
