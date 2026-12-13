import Fujii.SharpnessPairCatalogAssembly
import Fujii.SharpnessTopCount

/-! The exact contour count at height 1127 applied to the two finite sharpness comparisons. -/

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessZeroCatalog (betaHardy)

/-- The Hardy function changes sign in the open interval of catalog row `i`. -/
def CatalogSign (i : Fin 1000) : Prop := betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0

/-- The 1000 strict sign changes exhaust the closed height window with simple zeros. -/
theorem catalog_simple_of_hardy (hsign : ∀ i, CatalogSign i) :
    (∀ i, ∃! z : StripZero, z.val.im ∈ Set.Ioo (catalogLo i) (catalogHi i)) ∧
    ∀ z : StripZero, 0 < z.val.im → z.val.im ≤ 1127 →
      z.val.re = 1/2 ∧ z.val.im < 1127 ∧ zeroMultiplicity z = 1 := by
  apply SharpnessZeroCatalog.unique_in_brackets_and_simple
  · exact fun i ↦ ⟨(by norm_num : (0 : ℝ) ≤ 4).trans (catalog_endpoint_bounds i).1,
      (catalog_endpoint_bounds i).2⟩
  · exact catalog_disjoint
  · exact hsign
  · exact SharpnessZeroCount.betaZeroCount_1127

/-- The finite absolute and common-phase comparisons with the contour count discharged. -/
theorem window_bounds_of_hardy (hRH : RH4) (hsign : ∀ i, CatalogSign i) :
    windowAbsolute 20.404423534 ≤ 999999999956549741 / 10^18 ∧
    1000000014745471938 / 10^18 ≤ windowPhase 20.404424091 (betaPhaseOrbit (witness : ℝ)) :=
  window_bounds_of_hardy_and_count hRH hsign SharpnessZeroCount.betaZeroCount_1127

/-- The paper's fine interval follows from `RH4` and the endpoint sign changes. -/
theorem alphaStar_interval_of_hardy (hRH : RH4) (hsign : ∀ i, CatalogSign i) :
    20.404423534 < alphaStar ∧ alphaStar < 20.404424091 :=
  alphaStar_interval_of_hardy_and_count hRH hsign SharpnessZeroCount.betaZeroCount_1127

end Fujii.SharpnessFine.PairBounds
