import Fujii.CriticalOrder

/-! Continuity and signs of the critical curve of Lemma 3.2, in the paper's
positive parameter quadrant. `CriticalOrder` proves the two concrete comparisons. -/

open Set
namespace Fujii

/-- The critical order varies continuously with positive sharpness. -/
theorem continuousOn_criticalOrder (hRH : RH4) : ContinuousOn criticalOrder (Ioi 0) :=
  (lemma_three_two hRH).1

/-- Increasing sharpness strictly increases the critical order. -/
theorem strictMonoOn_criticalOrder (hRH : RH4) : StrictMonoOn criticalOrder (Ioi 0) :=
  (lemma_three_two hRH).2.1

/-- The sign of the supremum over real log-scales locates the order relative to the curve. -/
theorem normalizedRaceSup_sign_criticalOrder (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (0 < normalizedRaceSup a r ↔ r < criticalOrder a) ∧
    (normalizedRaceSup a r = 0 ↔ r = criticalOrder a) ∧
    (normalizedRaceSup a r < 0 ↔ criticalOrder a < r) := by
  have h := peak_strictAnti_order hRH ha
  exact ⟨peak_pos_iff_lt_criticalOrder_of_strictAnti hRH ha h hr,
    peak_zero_iff_eq_criticalOrder_of_strictAnti hRH ha h hr,
    peak_neg_iff_criticalOrder_lt_of_strictAnti hRH ha h hr⟩

end Fujii
