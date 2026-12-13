import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw12 : checkRows seeds anchor13 anchor12 table12.toList = true := by
  decide +kernel

theorem strip12 : verifyStrip seeds anchors table 12 = true := by
  change true && checkRows seeds anchor13 anchor12 table12.toList = true
  exact raw12

private theorem raw13 : checkRows seeds anchor14 anchor13 table13.toList = true := by
  decide +kernel

theorem strip13 : verifyStrip seeds anchors table 13 = true := by
  change true && checkRows seeds anchor14 anchor13 table13.toList = true
  exact raw13

private theorem raw14 : checkRows seeds anchor15 anchor14 table14.toList = true := by
  decide +kernel

theorem strip14 : verifyStrip seeds anchors table 14 = true := by
  change true && checkRows seeds anchor15 anchor14 table14.toList = true
  exact raw14

private theorem raw15 : checkRows seeds anchor16 anchor15 table15.toList = true := by
  decide +kernel

theorem strip15 : verifyStrip seeds anchors table 15 = true := by
  change true && checkRows seeds anchor16 anchor15 table15.toList = true
  exact raw15

private theorem raw16 : checkRows seeds anchor17 anchor16 table16.toList = true := by
  decide +kernel

theorem strip16 : verifyStrip seeds anchors table 16 = true := by
  change true && checkRows seeds anchor17 anchor16 table16.toList = true
  exact raw16

private theorem raw17 : checkRows seeds anchor18 anchor17 table17.toList = true := by
  decide +kernel

theorem strip17 : verifyStrip seeds anchors table 17 = true := by
  change true && checkRows seeds anchor18 anchor17 table17.toList = true
  exact raw17

end Fujii.Tangency.MeshPrimes
