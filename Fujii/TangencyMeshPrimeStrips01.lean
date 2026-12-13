import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw06 : checkRows seeds anchor07 anchor06 table06.toList = true := by
  decide +kernel

theorem strip06 : verifyStrip seeds anchors table 6 = true := by
  change true && checkRows seeds anchor07 anchor06 table06.toList = true
  exact raw06

private theorem raw07 : checkRows seeds anchor08 anchor07 table07.toList = true := by
  decide +kernel

theorem strip07 : verifyStrip seeds anchors table 7 = true := by
  change true && checkRows seeds anchor08 anchor07 table07.toList = true
  exact raw07

private theorem raw08 : checkRows seeds anchor09 anchor08 table08.toList = true := by
  decide +kernel

theorem strip08 : verifyStrip seeds anchors table 8 = true := by
  change true && checkRows seeds anchor09 anchor08 table08.toList = true
  exact raw08

private theorem raw09 : checkRows seeds anchor10 anchor09 table09.toList = true := by
  decide +kernel

theorem strip09 : verifyStrip seeds anchors table 9 = true := by
  change true && checkRows seeds anchor10 anchor09 table09.toList = true
  exact raw09

private theorem raw10 : checkRows seeds anchor11 anchor10 table10.toList = true := by
  decide +kernel

theorem strip10 : verifyStrip seeds anchors table 10 = true := by
  change true && checkRows seeds anchor11 anchor10 table10.toList = true
  exact raw10

private theorem raw11 : checkRows seeds anchor12 anchor11 table11.toList = true := by
  decide +kernel

theorem strip11 : verifyStrip seeds anchors table 11 = true := by
  change true && checkRows seeds anchor12 anchor11 table11.toList = true
  exact raw11

end Fujii.Tangency.MeshPrimes
