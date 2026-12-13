import Fujii.FractionalLaplaceDilation
import Fujii.FractionalLaplaceRaceAverage
import Fujii.FractionalLaplaceInversion
import Fujii.ExponentialSlice
import Fujii.SharpnessWitness

/-! The complete monotonicity criterion of §3 in terms of the preceding prime race.
Positive dilation averages transfer complete monotonicity to larger Mellin orders.
The order-one obstruction therefore applies throughout `0 < r ≤ 1`. -/

noncomputable section
open MeasureTheory Set

namespace Fujii

/-- Complete monotonicity of the inverse-scale race persists at every larger Mellin order. -/
theorem fractionalRace_rescaled_completelyMonotone_of_order_lt {a r s : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hrs : r < s)
    (hcm : CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a)))) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a s (z ^ (-1 / a))) := by
  obtain ⟨P, hP⟩ := fractionalRace_rescaled_dilationAverage ha hr hrs (d := 2) (by norm_num)
  apply completelyMonotone_of_dilationAverage (μ := (P : Measure ℝ))
    (w := fractionalLaplaceDilationWeight a r s 2) (k := fun u => Real.exp (-a * u)) hcm
  · unfold fractionalLaplaceDilationWeight
    fun_prop
  · fun_prop
  · exact fun u => (fractionalLaplaceDilationWeight_pos ha (by norm_num) r s u).le
  · exact fun u => Real.exp_pos _
  · exact fun z hz => (hP z hz).1
  · exact fun z hz => (hP z hz).2

/-- The negative mass at `5^a` detected by the exponential race also obstructs the
fractional race on the order-one slice. -/
theorem fractionalRace_rescaled_one_not_completelyMonotone {a : ℝ} (ha : 0 < a) :
    ¬ CompletelyMonotone (fun z : ℝ => -fractionalRace a 1 (z ^ (-1 / a))) := by
  have heq : EqOn (fun z : ℝ => -fractionalRace a 1 (z ^ (-1 / a)))
      (fun z : ℝ => -expRace a (z ^ (-1 / a))) (Ioi 0) :=
    fun _ hz => congrArg Neg.neg (fractionalRace_one_eq_expRace ha (Real.rpow_pos_of_pos hz _))
  intro hcm
  apply expRace_rescaled_not_completelyMonotone a ha
  refine ⟨hcm.1.congr (fun _ hz => (heq hz).symm), fun j z hz => ?_⟩
  rw [← heq.iteratedDeriv_of_isOpen isOpen_Ioi j hz]
  exact hcm.2 j z hz

/-- All positive orders up to and including one fail complete monotonicity. -/
theorem fractionalRace_rescaled_not_completelyMonotone_of_le_one {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ¬ CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) := by
  rcases lt_or_eq_of_le hr₁ with hlt | rfl
  · exact fun hcm => fractionalRace_rescaled_one_not_completelyMonotone ha
      (fractionalRace_rescaled_completelyMonotone_of_order_lt ha hr hlt hcm)
  · exact fractionalRace_rescaled_one_not_completelyMonotone ha

/-- For positive real parameters, the inverse-scale race is completely monotone exactly
when its order exceeds one and the preceding-order race is nonpositive at every positive scale. -/
theorem fractionalRace_rescaled_completelyMonotone_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) ↔
      1 < r ∧ ∀ X > 0, fractionalRace a (r - 1) X ≤ 0 := by
  have hprev (h : 1 < r) :
      CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) ↔
        ∀ X > 0, fractionalRace a (r - 1) X ≤ 0 := by
    simpa only [sub_add_cancel] using
      (fractionalRace_rescaled_add_one_completelyMonotone_iff ha (sub_pos.mpr h))
  constructor
  · intro hcm
    have h : 1 < r := lt_of_not_ge fun hle =>
      fractionalRace_rescaled_not_completelyMonotone_of_le_one ha hr hle hcm
    exact ⟨h, (hprev h).mp hcm⟩
  · rintro ⟨h, hsign⟩
    exact (hprev h).mpr hsign

end Fujii
