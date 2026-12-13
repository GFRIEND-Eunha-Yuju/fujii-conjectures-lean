import Fujii.SharpnessHardySignsCheck0163
import Fujii.SharpnessHardySignsEndpoint

/-! A strict sign change at the original endpoints of pair 163, and the zero it encloses.
The one-based catalog label 163 means index 162. No simplicity or exhaustion assertion is made. -/
open Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessZeroCatalog
namespace Fujii.SharpnessHardySigns
set_option maxRecDepth 131072

/-- Both integer tests refer to the same catalog row and its two distinct endpoints. -/
theorem pairCheck_0163 : pairCheck low lowNodes (162 : Fin 1000) = true := by
  unfold pairCheck
  apply Bool.and_eq_true_iff.mpr
  exact ⟨check_0163_lo, check_0163_hi⟩

/-- The real Hardy values at the two tabulated endpoints have opposite signs. -/
theorem hardy_sign_0163 : betaHardy (catalogLo (162 : Fin 1000)) *
    betaHardy (catalogHi (162 : Fin 1000)) < 0 :=
  low_sign_of_check lowNodes lowNodes_length lowNodes_checked 162 (by decide) pairCheck_0163

/-- There is a critical-line zero strictly inside this interval, without assuming RH4. -/
theorem exists_zero_0163 : ∃ z : StripZero, z.val.re = 1 / 2 ∧
    z.val.im ∈ Set.Ioo (catalogLo (162 : Fin 1000)) (catalogHi (162 : Fin 1000)) :=
  exists_stripZero_of_signChange (catalog_endpoint_bounds (162 : Fin 1000)).2.1 hardy_sign_0163

end Fujii.SharpnessHardySigns
