import Fujii.RaceMultiplierAverage

/-! Removing the Mellin-line tilt turns positive log-scale translation into a
positive average of ordinary dilations of the inverse-scale prime race. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Fujii

/-- Weight after removing the `d`-line normalization. The dilation factor is `exp (-a*u)`. -/
def fractionalLaplaceDilationWeight (a r s d u : ℝ) : ℝ :=
  (mellinSymbol a s d).re / (mellinSymbol a r d).re * Real.exp (-d * u)

theorem fractionalLaplaceDilationWeight_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r s u : ℝ) :
    0 < fractionalLaplaceDilationWeight a r s d u :=
  mul_pos (div_pos (symbol_axis_re_pos ha hd s) (symbol_axis_re_pos ha hd r)) (Real.exp_pos _)

private lemma dilated_scale {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (u : ℝ) :
    (Real.exp (-a * u) * z) ^ (-1/a) = Real.exp (Real.log z * (-1/a) + u) := by
  rw [Real.rpow_def_of_pos (mul_pos (Real.exp_pos _) hz), Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]
  congr 1
  field_simp; ring

private lemma untilt_translate {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r s y u : ℝ) :
    (-((mellinSymbol a s d).re * Real.exp (d*y))) * raceLineProfile a r d (y+u) =
      fractionalLaplaceDilationWeight a r s d u * (-fractionalRace a r (Real.exp (y+u))) := by
  rw [raceLineProfile, fractionalLaplaceDilationWeight, show -(d*(y+u)) = -(d*y)+(-d*u) by ring,
    Real.exp_add, Real.exp_neg (d*y)]
  field_simp [(symbol_axis_re_pos ha hd r).ne', (Real.exp_pos (d*y)).ne']

/-- At larger order the actual inverse-scale race is an absolutely convergent positive
average of dilations of the smaller-order race. The same law works for every `z > 0`. -/
theorem fractionalRace_rescaled_dilationAverage {a r s d : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hrs : r < s) (hd : 1 < d) :
    ∃ P : ProbabilityMeasure ℝ, ∀ z > 0,
      Integrable (fun u => fractionalLaplaceDilationWeight a r s d u *
        (-fractionalRace a r ((Real.exp (-a*u) * z)^(-1/a)))) (P : Measure ℝ) ∧
      -fractionalRace a s (z^(-1/a)) = ∫ u, fractionalLaplaceDilationWeight a r s d u *
        (-fractionalRace a r ((Real.exp (-a*u) * z)^(-1/a))) ∂(P : Measure ℝ) := by
  have hd0 := zero_lt_one.trans hd
  obtain ⟨P,hP⟩ := exists_raceLineProfile_translationAverage ha hr ha (hr.trans hrs) hd
    (fun v hv => (levyDensityDiff_pos_of_r_lt ha hrs hv d).le)
  refine ⟨P, fun z hz => ?_⟩
  let y := Real.log z * (-1/a)
  let L := -((mellinSymbol a s d).re * Real.exp (d*y))
  have hterm (u : ℝ) : L * raceLineProfile a r d (y+u) =
      fractionalLaplaceDilationWeight a r s d u * (-fractionalRace a r ((Real.exp (-a*u) * z)^(-1/a))) := by
    rw [dilated_scale ha hz]
    exact untilt_translate ha hd0 r s y u
  have htarget : L * raceLineProfile a s d y = -fractionalRace a s (z^(-1/a)) := by
    rw [Real.rpow_def_of_pos hz]
    simpa only [fractionalLaplaceDilationWeight, add_zero, mul_zero, Real.exp_zero,
      mul_one, div_self (symbol_axis_re_pos ha hd0 s).ne', one_mul] using untilt_translate ha hd0 s s y 0
  constructor
  · exact ((integrable_raceLineProfile_translate ha hr hd P y).const_mul L).congr (.of_forall hterm)
  · rw [← htarget, hP y, ← integral_const_mul]
    exact integral_congr_ae (.of_forall hterm)

end Fujii
