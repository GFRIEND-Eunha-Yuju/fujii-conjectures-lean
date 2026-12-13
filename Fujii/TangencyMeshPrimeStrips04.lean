import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw24 : checkRows seeds anchor25 anchor24 table24.toList = true := by
  decide +kernel

theorem strip24 : verifyStrip seeds anchors table 24 = true := by
  change true && checkRows seeds anchor25 anchor24 table24.toList = true
  exact raw24

private theorem raw25 : checkRows seeds anchor26 anchor25 table25.toList = true := by
  decide +kernel

theorem strip25 : verifyStrip seeds anchors table 25 = true := by
  change true && checkRows seeds anchor26 anchor25 table25.toList = true
  exact raw25

private theorem raw26 : checkRows seeds anchor27 anchor26 table26.toList = true := by
  decide +kernel

theorem strip26 : verifyStrip seeds anchors table 26 = true := by
  change true && checkRows seeds anchor27 anchor26 table26.toList = true
  exact raw26

private theorem raw27 : checkRows seeds anchor28 anchor27 table27.toList = true := by
  decide +kernel

theorem strip27 : verifyStrip seeds anchors table 27 = true := by
  change true && checkRows seeds anchor28 anchor27 table27.toList = true
  exact raw27

private theorem raw28 : checkRows seeds anchor29 anchor28 table28.toList = true := by
  decide +kernel

theorem strip28 : verifyStrip seeds anchors table 28 = true := by
  change true && checkRows seeds anchor29 anchor28 table28.toList = true
  exact raw28

private theorem raw29 : checkRows seeds anchor30 anchor29 table29.toList = true := by
  decide +kernel

theorem strip29 : verifyStrip seeds anchors table 29 = true := by
  change true && checkRows seeds anchor30 anchor29 table29.toList = true
  exact raw29

end Fujii.Tangency.MeshPrimes
