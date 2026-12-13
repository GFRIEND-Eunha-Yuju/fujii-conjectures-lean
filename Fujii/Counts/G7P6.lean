import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_616751 : Segment 616751 616769 2 1 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_7_6 : Segment 616751 616769 2 1 1 0 :=
  block_616751

end Fujii.FiniteRace
