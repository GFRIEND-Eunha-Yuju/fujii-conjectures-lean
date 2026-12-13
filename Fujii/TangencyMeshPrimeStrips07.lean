import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw42 : checkRows seeds anchor43 anchor42 table42.toList = true := by
  decide +kernel

theorem strip42 : verifyStrip seeds anchors table 42 = true := by
  change true && checkRows seeds anchor43 anchor42 table42.toList = true
  exact raw42

private theorem raw43 : checkRows seeds anchor44 anchor43 table43.toList = true := by
  decide +kernel

theorem strip43 : verifyStrip seeds anchors table 43 = true := by
  change true && checkRows seeds anchor44 anchor43 table43.toList = true
  exact raw43

private theorem raw44 : checkRows seeds anchor45 anchor44 table44.toList = true := by
  decide +kernel

theorem strip44 : verifyStrip seeds anchors table 44 = true := by
  change true && checkRows seeds anchor45 anchor44 table44.toList = true
  exact raw44

private theorem raw45 : checkRows seeds anchor46 anchor45 table45.toList = true := by
  decide +kernel

theorem strip45 : verifyStrip seeds anchors table 45 = true := by
  change true && checkRows seeds anchor46 anchor45 table45.toList = true
  exact raw45

private theorem raw46 : checkRows seeds anchor47 anchor46 table46.toList = true := by
  decide +kernel

theorem strip46 : verifyStrip seeds anchors table 46 = true := by
  change true && checkRows seeds anchor47 anchor46 table46.toList = true
  exact raw46

private theorem raw47 : checkRows seeds anchor48 anchor47 table47.toList = true := by
  decide +kernel

theorem strip47 : verifyStrip seeds anchors table 47 = true := by
  change true && checkRows seeds anchor48 anchor47 table47.toList = true
  exact raw47

end Fujii.Tangency.MeshPrimes
