import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_26861 : Segment 26861 26862 0 (-1) (-1) 2 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_5_0 : Segment 26861 26862 0 (-1) (-1) 2 :=
  block_26861

end Fujii.FiniteRace
