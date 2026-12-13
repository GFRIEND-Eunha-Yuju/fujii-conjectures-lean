import Fujii.RaceMultiplierInversion
import Fujii.RaceMultiplierLaw

/-! Positive translation averaging of the actual prime sum on a Mellin line `d > 1`. -/

noncomputable section
open Complex MeasureTheory ProbabilityTheory Filter Set
namespace Fujii

private lemma integrable_fourier_translate_kernel {f : ℝ → ℂ} (hf : Integrable f)
    (P : ProbabilityMeasure ℝ) (y : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * raceCharacter p.1 (y + p.2))
      (volume.prod (P : Measure ℝ)) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ raceCharacter p.1 (y + p.2)) := by
    unfold raceCharacter; fun_prop
  have hp := hf.comp_fst (P : Measure ℝ)
  apply hp.norm.mono' (hp.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact .of_forall fun p ↦ by simp

/-- Multiplication by a characteristic function averages the translates of the inverse
Fourier integral, with translation `y + z` for the angular-frequency convention. -/
theorem raceFourierValue_mul_charFun {f : ℝ → ℂ} (hf : Integrable f)
    (P : ProbabilityMeasure ℝ) (y : ℝ) :
    raceFourierValue (fun t ↦ f t * charFun (P : Measure ℝ) t) y =
      ∫ z, raceFourierValue f (y + z) ∂(P : Measure ℝ) := by
  have hinner (t : ℝ) : f t * charFun (P : Measure ℝ) t * raceCharacter t y =
      ∫ z, f t * raceCharacter t (y + z) ∂(P : Measure ℝ) := by
    simp_rw [raceCharacter_add, ← mul_assoc]
    rw [integral_const_mul, charFun_apply_real]
    change f t * (∫ z, raceCharacter t z ∂(P : Measure ℝ)) * raceCharacter t y = _
    ring
  simp only [raceFourierValue, integral_smul]
  congr 1
  exact (integral_congr_ae (.of_forall hinner)).trans
    (integral_integral_swap (f := fun t z ↦ f t * raceCharacter t (y + z))
      (integrable_fourier_translate_kernel hf P y))

private lemma raceFourierData_mul_multiplier (a₁ r₁ a₂ r₂ d t : ℝ) :
    raceFourierData a₁ r₁ d t * raceSymbolMultiplier a₁ r₁ a₂ r₂ d t =
      raceFourierData a₂ r₂ d t := by
  unfold raceFourierData raceSymbolMultiplier
  field_simp [mellinSymbol_ne_zero]

/-- A translated line profile is integrable against any probability measure. -/
theorem integrable_raceLineProfile_translate {a r d : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 1 < d) (P : ProbabilityMeasure ℝ) (y : ℝ) :
    Integrable (fun z ↦ raceLineProfile a r d (y + z)) (P : Measure ℝ) := by
  have h : Integrable (fun z ↦ raceFourierValue (raceFourierData a r d) (y + z))
      (P : Measure ℝ) :=
    (integrable_fourier_translate_kernel (integrable_raceFourierData ha hr hd) P y).integral_prod_right.smul (1 / (2 * Real.pi) : ℝ)
  have hre : Integrable (fun z ↦ (raceFourierValue (raceFourierData a r d) (y + z)).re)
      (P : Measure ℝ) := h.re
  simpa only [raceFourierValue_eq_raceLineProfile ha hr hd, Complex.ofReal_re] using hre

/-- A nonnegative Lévy density difference produces a single probability law averaging
all translates of the normalized real prime sum on `d > 1`. -/
theorem exists_raceLineProfile_translationAverage {a₁ r₁ a₂ r₂ d : ℝ}
    (ha₁ : 0 < a₁) (hr₁ : 0 < r₁) (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) (hd : 1 < d)
    (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ d v) :
    ∃ P : ProbabilityMeasure ℝ, ∀ y : ℝ, raceLineProfile a₂ r₂ d y =
      ∫ z, raceLineProfile a₁ r₁ d (y + z) ∂(P : Measure ℝ) := by
  obtain ⟨P, hP⟩ := exists_raceSymbolMultiplier_law ha₁ ha₂ (zero_lt_one.trans hd) hD
  refine ⟨P, fun y ↦ Complex.ofReal_injective ?_⟩
  have h := raceFourierValue_mul_charFun (integrable_raceFourierData ha₁ hr₁ hd) P y
  simpa only [hP, raceFourierData_mul_multiplier, raceFourierValue_eq_raceLineProfile ha₁ hr₁ hd,
    raceFourierValue_eq_raceLineProfile ha₂ hr₂ hd, integral_complex_ofReal] using h

end Fujii
