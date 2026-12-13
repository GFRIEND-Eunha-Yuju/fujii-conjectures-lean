import Fujii.SharpnessHardySignsNodesLow
import Fujii.SharpnessHardySignsDisks

/-! Integer replay at both original endpoints of catalog pair 163. -/
open Fujii.SharpnessFine.PairBounds
namespace Fujii.SharpnessHardySigns
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private abbrev i : Fin 1000 := 162

theorem check_0163_lo : endpointCheck low lowNodes (rowAt i.val).lo (bracketDen (focusAt i))
    ((valueRow i).loRe, (valueRow i).loIm) = true := by decide +kernel

theorem check_0163_hi : endpointCheck low lowNodes ((rowAt i.val).lo+5) (bracketDen (focusAt i))
    ((valueRow i).hiRe, (valueRow i).hiIm) = true := by decide +kernel

end Fujii.SharpnessHardySigns
