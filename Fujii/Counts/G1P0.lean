import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_3 : Segment 3 5 0 1 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_1_0 : Segment 3 5 0 1 1 0 :=
  block_3

end Fujii.FiniteRace
