import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0998
import HardyBatch.Row0999
import HardyBatch.Row1000

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0998_1000 : SignSpan 997 1000 :=
  (@SignSpan.join 997 998 1000
    (SignSpan.single ⟨997, by decide⟩ hardy_sign_0998)
    (@SignSpan.join 998 999 1000
    (SignSpan.single ⟨998, by decide⟩ hardy_sign_0999)
    (SignSpan.single ⟨999, by decide⟩ hardy_sign_1000)))

end Fujii.SharpnessFine.PairBounds
