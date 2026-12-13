import Fujii.SharpnessCatalog
import Fujii.TangencyBlockIntervalComparison
import Fujii.AbsoluteCrossing
import Fujii.CriticalCurve
import Fujii.CriticalNeighborhood
import Fujii.DusartTail
import Fujii.ExponentialEndpointAssembly
import Fujii.ExponentialSlice
import Fujii.FifthOrderWitness
import Fujii.FifthSpectral
import Fujii.FractionalLaplaceCorollary
import Fujii.FractionalSmallScaleAsymptotic
import Fujii.IntegerConsequences
import Fujii.IntegerIdentification
import Fujii.KernelPositivity
import Fujii.LandauConverse
import Fujii.OpenQuestions
import Fujii.OriginalConjectures
import Fujii.SharpnessFine
import Fujii.SharpnessFinePairs
import Fujii.SharpnessPairPhase
import Fujii.SharpnessTopEdge
import Fujii.SharpnessWitness
import Fujii.SharpnessZeroCatalog
import Fujii.TangencyBlockGamma
import Fujii.TangencyBox
import Fujii.TangencyCertificate
import Fujii.TangencyConsequences
import Fujii.TangencyQuadrature
import Fujii.IntegerTheorem
import Fujii.OriginalLimits
import Fujii.TangencyFinal
import Fujii.FractionalLaplaceEndpoint
import Fujii.RaceMultiplierEndpointGeometry
import Fujii.WeightedHistory.Historical
import PrimeRouteReview.FiniteRHJoin
import Zeta.Main
import IntroProgress.Equivalences
import IntroProgress.Converse

/-! Public results for the exponential, integer and fractional prime races.
The source statements and their hypotheses are recorded in `docs/PAPER-COVERAGE.md`. -/

/-! # Lemma 2.1 and Theorem 2.2 of *On the Fujii conjectures*

The bounded-height check for ordinary zeta is proved in `Zeta.Main`.
The hypothesis `RH4` in these statements concerns the nonprincipal character
modulo four only.
-/


open Set Filter
namespace Fujii

/-- Lemma 2.1, including the strict quantitative conclusion at `X = 10^6`. -/
theorem lemma_two_one (hRH : RH4) :
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10 : ℝ)^6 ≤ X → expRace alphaStar X < -0.8 * Real.sqrt X / (Real.log X)^2) := by
  obtain ⟨_, _, h⟩ := PrimeRouteReview.exists_fourFifths_prime_obligation
  exact h hRH (fun _ ht ↦ PrimeRouteReview.count_of_finiteRH Zeta.riemannHypothesisUpTo_1895609
    ((by norm_num : (599 : ℝ) ≤ 2097751).trans ht.1.le))

/-- Theorem 2.2: through `alphaStar` the race is negative at every positive scale and
its limit is `−∞`. Beyond `alphaStar` both extremal infinite limits are attained
as the limsup and liminf, respectively. -/
theorem theorem_two_two (hRH : RH4) :
    alphaStar ∈ Ioo 10 45 ∧
    (∀ a > 0, a ≤ alphaStar → (∀ X > 0, expRace a X < 0) ∧ Tendsto (expRace a) atTop atBot) ∧
    (∀ a > alphaStar, limsup (fun X ↦ (expRace a X : EReal)) atTop = ⊤ ∧
      liminf (fun X ↦ (expRace a X : EReal)) atTop = ⊥) :=
  ⟨(alphaStar_spec hRH).1, fun _ ha hle ↦
    ⟨expRace_neg_of_sharpness_le ha hle (lemma_two_one hRH).1,
      (expRace_tendsto_atBot_iff_le_alphaStar hRH ha).2 hle⟩,
    fun _ ha ↦ expRace_limsup_liminf_of_alphaStar_lt hRH ha⟩

end Fujii

/-! # Phase geometry and the complete-monotonicity criterion -/

open Set
namespace Fujii

private theorem endpoint_tail (hRH : RH4) (X : ℝ) (hX : (10 : ℝ)^6 < X) :
    expRace alphaStar X < 0 :=
  (lemma_two_one hRH).1 X ((by norm_num : (0 : ℝ) < 10^6).trans hX)

/-- Theorem 3.3: separation of the thresholds at `a = 1`, and coincidence on an
open interval containing `alphaStar`. -/
theorem theorem_three_three (hRH : RH4) :
    (criticalOrder 1 < 1/5 ∧ 1/5 < allScaleOrder 1) ∧
      ∃ l u : ℝ, 0 < l ∧ l < alphaStar ∧ alphaStar < u ∧
        ∀ a ∈ Ioo l u, allScaleOrder a = criticalOrder a :=
  theorem_three_three_of_endpoint_tail hRH (endpoint_tail hRH)

/-- The complete-monotonicity criterion following Theorem 3.3. The lower
endpoint `1 + allScaleOrder a` is included. -/
theorem fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder
    (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ ↦ -fractionalRace a r (z ^ (-1 / a))) ↔
      1 + allScaleOrder a ≤ r :=
  fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_endpoint_tail
    hRH (fun X hX ↦ (endpoint_tail hRH X hX).le) ha hr

end Fujii
