import Fujii.SharpnessCatalogSignsHigh
import Fujii.SharpnessCatalogSignsLow
import Fujii.SharpnessHardySignPair0163
import HardyBatch.Legacy0164
import Fujii.SharpnessHardySignsRow0165

/-! # Fine enclosure from the complete Hardy catalog

The catalog covers the first 1,000 positive zero ordinates, with the count
through height 1127 taken with multiplicity. The Hardy signs themselves are
unconditional; the application to the sharpness uses the paper's `RH4`.
-/
namespace Fujii.SharpnessFine.PairBounds
open SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi

/-- Strict sign changes in all 1,000 original cells of the catalog. -/
theorem catalogSigns : SignSpan 0 1000 :=
  @SignSpan.join 0 162 1000 catalogSigns_high
    (@SignSpan.join 162 165 1000
      (@SignSpan.join 162 163 165 (SignSpan.single (162 : Fin 1000) hardy_sign_0163)
        (@SignSpan.join 163 164 165 (SignSpan.single (163 : Fin 1000) hardy_sign_0164)
          (SignSpan.single (164 : Fin 1000) hardy_sign_0165)))
      catalogSigns_low)

/-- The fine interval in the introduction, with no separate zero data assumed. -/
theorem alphaStar_interval (hRH : RH4) :
    20.404423534 < alphaStar ∧ alphaStar < 20.404424091 := by
  have hsign := catalogSigns
  unfold SignSpan at hsign
  exact alphaStar_interval_of_hardy hRH (fun i ↦ hsign i (Nat.zero_le _) i.isLt)

end Fujii.SharpnessFine.PairBounds
