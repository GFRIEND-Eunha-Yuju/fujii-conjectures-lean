import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_616769 : Segment 616769 617793 1 3 (-8) 1270 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_617793 : Segment 617793 618817 3 7 (-8) 60 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_618817 : Segment 618817 619841 7 6 (-8) 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_619841 : Segment 619841 620865 6 8 (-8) 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_620865 : Segment 620865 621889 8 9 (-8) 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_621889 : Segment 621889 622913 9 (-4) (-8) 338 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_622913 : Segment 622913 623937 (-4) (-1) (-8) 3030 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_623937 : Segment 623937 624961 (-1) 8 (-8) 342 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_624961 : Segment 624961 625985 8 11 (-8) 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_625985 : Segment 625985 627009 11 2 (-8) 66 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_627009 : Segment 627009 628033 2 (-2) (-8) 670 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_628033 : Segment 628033 629057 (-2) (-2) (-8) 1822 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_629057 : Segment 629057 630081 (-2) 5 (-8) 1794 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_630081 : Segment 630081 631105 5 3 (-8) 214 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_631105 : Segment 631105 632129 3 4 (-8) 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_632129 : Segment 632129 633153 4 0 (-8) 534 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_633153 : Segment 633153 633883 0 0 (-8) 1472 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_8_0 : Segment 616769 633883 1 0 (-8) 11612 :=
  (@segment_join 616769 624961 633883 1 8 0 (-8) 5040 6572 (@segment_join 616769 620865 624961 1 8 8 (-8) 1330 3710 (@segment_join 616769 618817 620865 1 7 8 (-8) 1330 0 (@segment_join 616769 617793 618817 1 3 7 (-8) 1270 60 block_616769 block_617793) (@segment_join 618817 619841 620865 7 6 8 (-8) 0 0 block_618817 block_619841)) (@segment_join 620865 622913 624961 8 (-4) 8 (-8) 338 3372 (@segment_join 620865 621889 622913 8 9 (-4) (-8) 0 338 block_620865 block_621889) (@segment_join 622913 623937 624961 (-4) (-1) 8 (-8) 3030 342 block_622913 block_623937))) (@segment_join 624961 629057 633883 8 (-2) 0 (-8) 2558 4014 (@segment_join 624961 627009 629057 8 2 (-2) (-8) 66 2492 (@segment_join 624961 625985 627009 8 11 2 (-8) 0 66 block_624961 block_625985) (@segment_join 627009 628033 629057 2 (-2) (-2) (-8) 670 1822 block_627009 block_628033)) (@segment_join 629057 631105 633883 (-2) 3 0 (-8) 2008 2006 (@segment_join 629057 630081 631105 (-2) 5 3 (-8) 1794 214 block_629057 block_630081) (@segment_join 631105 632129 633883 3 4 0 (-8) 0 2006 block_631105 (@segment_join 632129 633153 633883 4 0 0 (-8) 534 1472 block_632129 block_633153)))))

end Fujii.FiniteRace
