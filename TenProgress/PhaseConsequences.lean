import TenProgress.AllScales
import Fujii.RaceMultiplierEndpointBounds

/-! # Strict separation and the resolved clauses of the exponential classification

These proofs use the all-scale sign at sharpness ten, not the effective ordinary-zeta
estimate at the critical sharpness. The neighborhood clause of Theorem 3.3 is not a
consequence of the strict separation at one and is not asserted here. -/
open Set Filter
namespace Fujii.TenProgress

/-- Theorem 3.3, first clause. One admissible positive pair suffices for the lower
bound on the all-scale order. The spectral upper bound is strict as well. -/
theorem fifth_order_gap (hRH : RH4) : criticalOrder 1 < 1/5 ∧ 1/5 < allScaleOrder 1 := by
  obtain ⟨r, hr⟩ := admissible_nonempty hRH (one_pos : (0:ℝ) < 1)
  exact fifth_order_gap_of_admissible_pair hRH one_pos (r₀ := r) hr

/-- Immediately before Theorem 3.3: for every positive sharpness, the admissible
orders form a closed upper ray, and its attained endpoint is at least the critical order. -/
theorem admissible_ray (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    admissibleOrders a = Ici (allScaleOrder a) ∧ 0 < criticalOrder a ∧
      criticalOrder a ≤ allScaleOrder a := by
  have hn := admissible_nonempty hRH ha
  exact ⟨admissibleOrders_eq_Ici_allScaleOrder hRH ha hn,
    (criticalOrder_spec_of_strictAnti hRH ha (peak_strictAnti_order hRH ha)).1,
    criticalOrder_le_allScaleOrder hRH ha hn⟩

/-- All asymptotic clauses of Theorem 2.2, including the critical endpoint, and
strict negativity on every scale for all positive sharpnesses up to and including ten.
No all-scale assertion for the remaining sharpnesses is implicit here. -/
theorem exponential_classification (hRH : RH4) :
    alphaStar ∈ Ioo 10 45 ∧
    (∀ a > 0, Tendsto (expRace a) atTop atBot ↔ a ≤ alphaStar) ∧
    (∀ a > alphaStar, limsup (fun X ↦ (expRace a X : EReal)) atTop = ⊤ ∧
      liminf (fun X ↦ (expRace a X : EReal)) atTop = ⊥) ∧
    (∀ a > 0, a ≤ 10 → ∀ X > 0, expRace a X < 0) :=
  ⟨(alphaStar_spec hRH).1, fun _ ha ↦ expRace_tendsto_atBot_iff_le_alphaStar hRH ha,
   fun _ ha ↦ expRace_limsup_liminf_of_alphaStar_lt hRH ha,
   fun _ ha hle ↦ expRace_neg_of_sharpness_le ha hle (ten_neg hRH)⟩

end Fujii.TenProgress
