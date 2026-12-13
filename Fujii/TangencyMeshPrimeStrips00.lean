import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw00 : checkRows seeds anchor01 anchor00 table00.toList = true := by
  decide +kernel

theorem strip00 : verifyStrip seeds anchors table 0 = true := by
  change true && checkRows seeds anchor01 anchor00 table00.toList = true
  exact raw00

private theorem raw01 : checkRows seeds anchor02 anchor01 table01.toList = true := by
  decide +kernel

theorem strip01 : verifyStrip seeds anchors table 1 = true := by
  change true && checkRows seeds anchor02 anchor01 table01.toList = true
  exact raw01

private theorem raw02 : checkRows seeds anchor03 anchor02 table02.toList = true := by
  decide +kernel

theorem strip02 : verifyStrip seeds anchors table 2 = true := by
  change true && checkRows seeds anchor03 anchor02 table02.toList = true
  exact raw02

private theorem raw03 : checkRows seeds anchor04 anchor03 table03.toList = true := by
  decide +kernel

theorem strip03 : verifyStrip seeds anchors table 3 = true := by
  change true && checkRows seeds anchor04 anchor03 table03.toList = true
  exact raw03

private theorem raw04 : checkRows seeds anchor05 anchor04 table04.toList = true := by
  decide +kernel

theorem strip04 : verifyStrip seeds anchors table 4 = true := by
  change true && checkRows seeds anchor05 anchor04 table04.toList = true
  exact raw04

private theorem raw05 : checkRows seeds anchor06 anchor05 table05.toList = true := by
  decide +kernel

theorem strip05 : verifyStrip seeds anchors table 5 = true := by
  change true && checkRows seeds anchor06 anchor05 table05.toList = true
  exact raw05

end Fujii.Tangency.MeshPrimes
