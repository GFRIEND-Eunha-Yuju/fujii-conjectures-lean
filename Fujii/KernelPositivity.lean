import Fujii.RaceMultiplierAverage

/-! # Strict positivity of the fractional inverse Mellin kernel

On a positive line `d`, the normalized Gamma symbol of `(a,r)` factors into
an order-one symbol of sharpness `b = a/r` on the line `d+b` and the
characteristic function of a probability measure. The order-one factor has a
strictly positive inverse Fourier integral at every log scale.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology

namespace Fujii

private def normalizedKernelSymbol (a r d t : ℝ) : ℂ :=
  mellinSymbol a r (vertical d t) / mellinSymbol a r d

private lemma normalizedKernelSymbol_ne_zero (a r d t : ℝ) : normalizedKernelSymbol a r d t ≠ 0 :=
  div_ne_zero (mellinSymbol_ne_zero a r (vertical d t)) (mellinSymbol_ne_zero a r d)

private lemma continuous_normalizedKernelSymbol {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r : ℝ) :
    Continuous (normalizedKernelSymbol a r d) :=
  ((analyticOnNhd_mellinSymbol ha r).continuousOn.comp_continuous
    (by unfold vertical; fun_prop) (fun t ↦ by simpa [rightHalfPlane])).div_const _

/-- An order-one symbol on a shifted line fits beneath the target jump density. -/
private lemma shifted_levyDensity_le {a r b : ℝ} (ha : 0 < a) (hr : 0 < r) (hb : 0 < b)
    (hab : r * b = a) (d : ℝ) {v : ℝ} (hv : 0 < v) :
    levyDensity b (d+b) v ≤ r * levyDensity a d v := by
  have hgap (c : ℝ) (hc : 0 < c) : 0 < 1 - Real.exp (-c * v) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hv))
  have hcomp : 1 - Real.exp (-a * v) ≤ r * (Real.exp (b * v) - 1) := calc
    1 - Real.exp (-a * v) ≤ a * v := by linarith [Real.add_one_le_exp (-a * v)]
    _ = r * (b * v) := by rw [← mul_assoc, hab]
    _ ≤ r * (Real.exp (b * v) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b * v)]) hr.le
  rw [levyDensity, levyDensity, ← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos hv (hgap b hb)) (mul_pos hv (hgap a ha))).2
  calc
    _ ≤ Real.exp (-(d+b)*v) * (v * (r * (Real.exp (b*v) - 1))) := by gcongr
    _ = _ := by
      rw [show -(d+b)*v = -d*v + -(b*v) by ring, Real.exp_add, neg_mul b, Real.exp_neg]
      field_simp [(Real.exp_pos (b*v)).ne']

/-- Remove one lower cutoff for a compensated density. Its uncompensated mass
and first moment need only be finite on the truncated half-lines. -/
private theorem exists_kernelLaw_of_cutoffs {D : ℝ → ℝ} {f : ℝ → ℂ} (drift : ℝ)
    (hmeas : Measurable D) (hpos : ∀ v > 0, 0 ≤ D v)
    (hmass : ∀ ε > 0, IntegrableOn D (Ioi ε))
    (hmoment : ∀ ε > 0, IntegrableOn (fun v ↦ v * D v) (Ioi ε))
    (hphase : ∀ t, IntegrableOn (fun v ↦ levyPhase t v * (D v : ℂ)) (Ioi 0))
    (hcont : ContinuousAt f 0)
    (hexp : ∀ t : ℝ, f t = Complex.exp ((t : ℂ) * I * drift +
      ∫ v in Ioi (0 : ℝ), levyPhase t v * (D v : ℂ))) :
    ∃ P : ProbabilityMeasure ℝ, ∀ t, charFun (P : Measure ℝ) t = f t := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let S (n : ℕ) := Ioi (ε n)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hmono : Monotone S := by
    intro i j hij
    apply Ioi_subset_Ioi
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hunion : (⋃ n, S n) = Ioi 0 := by
    ext v
    simp only [S, mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact (hε n).trans hn
    · intro hv
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hv)).exists
  have hcut (n : ℕ) : ∃ P : ProbabilityMeasure ℝ, ∀ t : ℝ,
      charFun (P : Measure ℝ) t = Complex.exp ((t : ℂ) * I * drift +
        ∫ v in S n, levyPhase t v * (D v : ℂ)) := by
    have hV : Integrable (fun v ↦ v * (S n).indicator D v) := by
      convert (hmoment (ε n) (hε n)).integrable_indicator measurableSet_Ioi using 1
      funext v
      by_cases hv : v ∈ S n <;> simp [S] at hv ⊢ <;> simp [hv]
    obtain ⟨P, hP⟩ := exists_charFun_compensated_density (D := (S n).indicator D)
      (hmeas.indicator measurableSet_Ioi) ((hmass _ (hε n)).integrable_indicator measurableSet_Ioi) hV
      (fun v ↦ by by_cases hv : v ∈ S n
                  · simpa [hv] using hpos v ((hε n).trans hv)
                  · simp [hv]) drift
    exact ⟨P, fun t ↦ (hP t).trans (by rw [integral_levyPhase_mul_indicator measurableSet_Ioi])⟩
  choose P hP using hcut
  apply exists_raceTranslationLaw_of_tendsto (P := P) hcont
  intro t
  have hint : IntegrableOn (fun v ↦ levyPhase t v * (D v : ℂ)) (⋃ n, S n) := hunion ▸ hphase t
  have hlim := tendsto_setIntegral_of_monotone (s := S) (fun _ ↦ measurableSet_Ioi) hmono hint
  rw [hunion] at hlim
  simp only [hP, hexp]
  exact Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add hlim)

/-- A difference of Gamma jump densities can compare symbols on distinct lines. -/
private theorem exists_shifted_kernelMultiplier {a r b d c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (hD : ∀ v > 0, levyDensity b c v ≤ r * levyDensity a d v) :
    ∃ P : ProbabilityMeasure ℝ, ∀ t : ℝ, charFun (P : Measure ℝ) t =
      normalizedKernelSymbol a r d t / normalizedKernelSymbol b 1 c t := by
  let D (v : ℝ) := r * levyDensity a d v - levyDensity b c v
  have hphase (t : ℝ) : (fun v ↦ levyPhase t v * (D v : ℂ)) =
      fun v ↦ (r : ℂ) * levyIntegrand a d t v - levyIntegrand b c t v := by
    funext v
    simp only [D, levyIntegrand, ofReal_sub, ofReal_mul]; ring
  apply exists_kernelLaw_of_cutoffs (D := D) (levyDrift a r d - levyDrift b 1 c)
  · exact ((measurable_levyDensity a d).const_mul r).sub (measurable_levyDensity b c)
  · exact fun v hv ↦ sub_nonneg.mpr (hD v hv)
  · exact fun ε hε ↦ ((integrableOn_levyDensity_Ioi ha hd hε).const_mul r).sub
      (integrableOn_levyDensity_Ioi hb hc hε)
  · intro ε hε
    have h := ((integrableOn_mul_levyDensity_Ioi ha hd hε).const_mul r).sub
      (integrableOn_mul_levyDensity_Ioi hb hc hε)
    exact h.congr (.of_forall fun v ↦ by dsimp [D]; ring)
  · intro t
    rw [hphase]
    exact ((integrableOn_levyIntegrand ha hd t).const_mul (r : ℂ)).sub
      (integrableOn_levyIntegrand hb hc t)
  · exact ((continuous_normalizedKernelSymbol ha hd r).div (continuous_normalizedKernelSymbol hb hc 1)
      (normalizedKernelSymbol_ne_zero b 1 c)).continuousAt
  · intro t
    rw [normalizedKernelSymbol, normalizedKernelSymbol, vertical, vertical,
      mellinSymbol_ratio_eq_levyExp ha hd, mellinSymbol_ratio_eq_levyExp hb hc, ← Complex.exp_sub,
      hphase, integral_sub ((integrableOn_levyIntegrand ha hd t).const_mul (r : ℂ))
        (integrableOn_levyIntegrand hb hc t), integral_const_mul, ofReal_sub, ofReal_one, one_mul]
    congr 1; ring

private lemma fourierValue_normalizedKernel {a r d : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) (y : ℝ) :
    raceFourierValue (normalizedKernelSymbol a r d) y =
      ((Real.exp (-(d*y)) * (inverseKernel a r (Real.exp (-y))).re /
        (mellinSymbol a r d).re : ℝ) : ℂ) := by
  have hx := Real.exp_pos (-y)
  have hpow (t : ℝ) : (Real.exp (-y) : ℂ) ^ (-vertical d t) =
      (Real.exp (d*y) : ℂ) * raceCharacter t y := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le,
      Real.log_exp, show ((-y : ℝ) : ℂ) * -vertical d t = ((d*y : ℝ) : ℂ) + (t : ℂ)*y*I by
        simp only [vertical, ofReal_neg, ofReal_mul]; ring, Complex.exp_add, ← ofReal_exp]
    rfl
  let k : ℂ := (Real.exp (-(d*y)) : ℂ) / mellinSymbol a r d
  have hfac (t : ℝ) : normalizedKernelSymbol a r d t * raceCharacter t y =
      k * ((Real.exp (-y) : ℂ) ^ (-vertical d t) * mellinSymbol a r (vertical d t)) := by
    rw [hpow]
    dsimp only [k, normalizedKernelSymbol]
    rw [Real.exp_neg, ofReal_inv]
    field_simp [mellinSymbol_ne_zero a r d, ofReal_ne_zero.mpr (Real.exp_pos (d*y)).ne']
  have haxis : ((mellinSymbol a r d).re : ℂ) = mellinSymbol a r d := by
    simp only [mellinSymbol_real ha hd, ofReal_re]
  rw [raceFourierValue, ofReal_div, ofReal_mul, haxis, ofReal_re_inverseKernel ha hr hx,
    inverseKernel_eq_line ha hr hx hd, mellinInv, Complex.real_smul, Complex.real_smul]
  simp_rw [hfac, smul_eq_mul]
  rw [integral_const_mul]
  dsimp only [k, vertical]; ring

private def tiltedExponential (b c y : ℝ) : ℝ :=
  Real.exp (-(c*y)) * expKernel b (Real.exp (-y)) / (mellinSymbol b 1 c).re

private lemma fourierValue_order_one {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (y : ℝ) :
    raceFourierValue (normalizedKernelSymbol b 1 c) y = (tiltedExponential b c y : ℂ) := by
  rw [fourierValue_normalizedKernel hb one_pos hc, inverseKernel_eq_line hb one_pos (Real.exp_pos _) hc,
    mellinInv_symbol_one hb hc (Real.exp_pos _)]
  rfl

private lemma integrable_fourier_re_translate {f : ℝ → ℂ} (hf : Integrable f)
    (P : ProbabilityMeasure ℝ) (y : ℝ) :
    Integrable (fun z ↦ (raceFourierValue f (y+z)).re) (P : Measure ℝ) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ raceCharacter p.1 (y+p.2)) := by unfold raceCharacter; fun_prop
  have hp := hf.comp_fst (P : Measure ℝ)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * raceCharacter p.1 (y+p.2))
      (volume.prod (P : Measure ℝ)) :=
    hp.norm.mono' (hp.aestronglyMeasurable.mul hc.aestronglyMeasurable) (.of_forall fun p ↦ by simp)
  exact (hprod.integral_prod_right.smul (1 / (2 * Real.pi) : ℝ)).re

/-- On every positive Mellin line the normalized inverse kernel is an average
of translates of a strictly positive order-one profile. One probability measure
works at every log scale `y`, and each translate is integrable against it. -/
theorem exists_inverseKernel_exponential_average {a r d : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    ∃ P : ProbabilityMeasure ℝ, ∀ y : ℝ,
      let b := a / r
      let c : ℝ := d + b
      let g := fun z : ℝ ↦ Real.exp (-(c*(y+z))) * expKernel b (Real.exp (-(y+z))) /
        (mellinSymbol b 1 c).re
      Integrable g (P : Measure ℝ) ∧
        Real.exp (-(d*y)) * (inverseKernel a r (Real.exp (-y))).re / (mellinSymbol a r d).re =
          ∫ z, g z ∂(P : Measure ℝ) := by
  let b := a / r
  have hb : 0 < b := div_pos ha hr
  have hc := add_pos hd hb
  obtain ⟨P, hP⟩ := exists_shifted_kernelMultiplier (r := r) ha hb hd hc (fun _ hv ↦
    shifted_levyDensity_le ha hr hb (mul_div_cancel₀ a hr.ne') d hv)
  have hprod (t : ℝ) : normalizedKernelSymbol b 1 (d+b) t * charFun (P : Measure ℝ) t =
      normalizedKernelSymbol a r d t := by
    rw [hP t]
    exact mul_div_cancel₀ (normalizedKernelSymbol a r d t) (normalizedKernelSymbol_ne_zero b 1 (d+b) t)
  have hf : Integrable (normalizedKernelSymbol b 1 (d+b)) :=
    (mellinSymbol_verticalIntegrable hb one_pos hc).div_const _
  refine ⟨P, fun y ↦ ⟨?_, ?_⟩⟩
  · change Integrable (fun z ↦ tiltedExponential b (d+b) (y+z)) (P : Measure ℝ)
    apply (integrable_fourier_re_translate (f := normalizedKernelSymbol b 1 (d+b)) hf P y).congr
    exact .of_forall fun z ↦ congrArg Complex.re (fourierValue_order_one hb hc (y+z))
  · apply Complex.ofReal_injective
    calc
      _ = raceFourierValue (normalizedKernelSymbol a r d) y :=
        (fourierValue_normalizedKernel ha hr hd y).symm
      _ = raceFourierValue (fun t ↦ normalizedKernelSymbol b 1 (d+b) t * charFun (P : Measure ℝ) t) y :=
        congrArg (fun f ↦ raceFourierValue f y) (funext hprod).symm
      _ = ∫ z, raceFourierValue (normalizedKernelSymbol b 1 (d+b)) (y+z) ∂(P : Measure ℝ) :=
        raceFourierValue_mul_charFun hf P y
      _ = ∫ z, (tiltedExponential b (d+b) (y+z) : ℂ) ∂(P : Measure ℝ) :=
        integral_congr_ae (.of_forall fun z ↦ fourierValue_order_one hb hc (y+z))
      _ = _ := integral_complex_ofReal

/-- The real inverse Mellin kernel of every positive real order and sharpness is
strictly positive at each point of the positive real axis. -/
theorem inverseKernel_re_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    0 < (inverseKernel a r x).re := by
  obtain ⟨P, havg⟩ := exists_inverseKernel_exponential_average (d := 1) ha hr one_pos
  let y := -Real.log x
  let b := a / r
  let g := fun z : ℝ ↦ tiltedExponential b (1+b) (y+z)
  have hb : 0 < b := div_pos ha hr
  have hg (z : ℝ) : 0 < g z := div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (symbol_axis_re_pos hb (add_pos one_pos hb) 1)
  have hi : Integrable g (P : Measure ℝ) := (havg y).1
  have heq : Real.exp (-(1*y)) * (inverseKernel a r (Real.exp (-y))).re / (mellinSymbol a r 1).re =
      ∫ z, g z ∂(P : Measure ℝ) := (havg y).2
  have hs : Function.support g = univ := eq_univ_of_forall fun z ↦ (hg z).ne'
  have hp : 0 < ∫ z, g z ∂(P : Measure ℝ) :=
    (integral_pos_iff_support_of_nonneg (f := g) (fun z ↦ (hg z).le) hi).2 (by simp [hs])
  rw [← heq] at hp
  have hnum := (div_pos_iff_of_pos_right (symbol_axis_re_pos ha one_pos r)).mp hp
  have hker := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hnum
  simpa only [y, neg_neg, Real.exp_log hx] using hker

end Fujii
