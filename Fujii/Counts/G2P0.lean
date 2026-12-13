import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_5 : Segment 5 463 1 0 0 8 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_2_0 : Segment 5 463 1 0 0 8 :=
  block_5

end Fujii.FiniteRace
