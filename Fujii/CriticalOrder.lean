import Fujii.LevyContraction
import Fujii.PeakComparison
import Fujii.CriticalCurveAssembly

/-! The critical order for the prime race under the Riemann hypothesis for the
nonprincipal character modulo four (Lemma 3.2 of *On the Fujii conjectures*).
The normalized Gamma ratio is the product of a compensated jump multiplier
and a common translation. Both parameter comparisons use that same factorization. -/
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology
namespace Fujii

/-- Strict action of the actual normalized symbols when the jump difference is positive. -/
lemma strictPhaseContraction_peakSymbolRatio {a₁ r₁ a₂ r₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hD : ∀ v > 0, 0 < levyDensityDiff a₁ r₁ a₂ r₂ (1/2) v) :
    StrictPhaseContraction (peakSymbolRatio a₁ r₁ a₂ r₂) := by
  let c : ℝ := 1/2
  have hc : 0 < c := by norm_num [c]
  let δ := levyDrift a₂ r₂ c - levyDrift a₁ r₁ c
  have hfac : peakSymbolRatio a₁ r₁ a₂ r₂ = compensatedChar (levyDensityDiff a₁ r₁ a₂ r₂ c) *
      (fun z ↦ (betaPhaseOrbit δ z : ℂ)) := by
    funext z
    have h := mellinSymbol_ratio_div_ratio_eq_levyExp ha₁ ha₂ hc r₁ r₂ z.val.im
    simp only [c, ofReal_div, ofReal_one, ofReal_ofNat] at h
    simp only [peakSymbolRatio, vertical, ofReal_div, ofReal_one, ofReal_ofNat]
    rw [h, Complex.exp_add, Pi.mul_apply, compensatedChar,
      betaPhaseOrbit, Circle.coe_exp, ofReal_mul]
    dsimp only [δ, c]
    rw [mul_right_comm (z.val.im : ℂ) I, mul_comm (Complex.exp _)]
  rw [hfac]
  exact (strictPhaseContraction_densityDiff ha₁ ha₂ hc hD).mul (phaseContraction_orbit δ)

/-- At fixed sharpness the normalized peak decreases strictly with the order. -/
theorem peak_strictAnti_order (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (normalizedRaceSup a) (Ioi 0) := by
  apply peak_strictAnti_order_of_strictMultiplier hRH ha
  intro s t _ hst
  exact (strictPhaseContraction_peakSymbolRatio ha ha
    (fun _ hv ↦ levyDensityDiff_pos_of_r_lt ha hst hv _)).strictUpper

/-- At fixed positive order the normalized peak increases strictly with sharpness. -/
theorem peak_strictMono_sharpness (hRH : RH4) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun a ↦ normalizedRaceSup a r) (Ioi 0) := by
  apply peak_strictMono_sharpness_of_strictMultiplier hRH hr
  intro a b ha hab
  exact (strictPhaseContraction_peakSymbolRatio (ha.trans hab) ha
    (fun _ hv ↦ levyDensityDiff_pos_of_a_lt ha hab hr hv _)).strictUpper

/-- Lemma 3.2, including the quantitative bound at the critical order used in its proof. -/
theorem lemma_three_two (hRH : RH4) :
    ContinuousOn criticalOrder (Ioi 0) ∧ StrictMonoOn criticalOrder (Ioi 0) ∧
      ∀ a > 0, (∃! r : ℝ, 0 < r ∧ normalizedRaceSup a r = 0) ∧
        (0 < criticalOrder a ∧ normalizedRaceSup a (criticalOrder a) = 0) ∧
        (∀ r ∈ Ioo 0 (criticalOrder a), ∀ X₀ B : ℝ,
          (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B)) ∧
        (∀ r > 0, Tendsto (fractionalRace a r) atTop atBot ↔ criticalOrder a ≤ r) ∧
        (∃ c > 0, ∀ᶠ X : ℝ in atTop,
          fractionalRace a (criticalOrder a) X ≤ -c * Real.sqrt X / (Real.log X)^2) :=
  lemma_three_two_of_comparisons hRH (fun ha ↦ peak_strictAnti_order hRH ha)
    (fun hr ↦ peak_strictMono_sharpness hRH hr)

end Fujii
