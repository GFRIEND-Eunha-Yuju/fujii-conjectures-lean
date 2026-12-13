import Fujii.Counts.G0P0
import Fujii.Counts.G1P0
import Fujii.Counts.G2P0
import Fujii.Counts.G3P0
import Fujii.Counts.G4P0
import Fujii.Counts.G5P0
import Fujii.Counts.G6P0
import Fujii.Counts.G7P0
import Fujii.Counts.G7P1
import Fujii.Counts.G7P2
import Fujii.Counts.G7P3
import Fujii.Counts.G7P4
import Fujii.Counts.G7P5
import Fujii.Counts.G7P6
import Fujii.Counts.G8P0
import Fujii.Counts.G9P0
import Fujii.Counts.G9P1
import Fujii.Counts.G9P2
import Fujii.Counts.G9P3
import Fujii.Counts.G9P4
import Fujii.Counts.G9P5
import Fujii.Counts.G9P6
import Fujii.Counts.G9P7
import Fujii.Counts.G9P8
import Fujii.Counts.G9P9
import Fujii.Counts.G9P10
import Fujii.Counts.G9P11
import Fujii.Counts.G9P12
import Fujii.Counts.G9P13
import Fujii.Counts.G9P14
import Fujii.Counts.G9P15
import Fujii.Counts.G9P16
import Fujii.Counts.G9P17
import Fujii.Counts.G9P18
import Fujii.Counts.G9P19
import Fujii.Counts.G9P20
import Fujii.Counts.G9P21
import Fujii.Counts.G9P22
import Fujii.Counts.G9P23
import Fujii.Counts.G9P24

namespace Fujii.FiniteRace

theorem region_0 : Segment 0 3 0 0 0 3 :=
  part_0_0

theorem region_1 : Segment 3 5 0 1 1 0 :=
  part_1_0

theorem region_2 : Segment 5 463 1 0 0 8 :=
  part_2_0

theorem region_3 : Segment 463 26833 0 1 1 0 :=
  part_3_0

theorem region_4 : Segment 26833 26861 1 0 0 18 :=
  part_4_0

theorem region_5 : Segment 26861 26862 0 (-1) (-1) 2 :=
  part_5_0

theorem region_6 : Segment 26862 26927 (-1) 0 (-1) 44 :=
  part_6_0

theorem region_7 : Segment 26927 616769 0 1 1 0 :=
  (@segment_join 26927 321839 616769 0 70 1 1 0 0 (@segment_join 26927 125231 321839 0 53 70 1 0 0 part_7_0 (@segment_join 125231 223535 321839 53 48 70 1 0 0 part_7_1 part_7_2)) (@segment_join 321839 518447 616769 70 73 1 1 0 0 (@segment_join 321839 420143 518447 70 79 73 1 0 0 part_7_3 part_7_4) (@segment_join 518447 616751 616769 73 2 1 1 0 0 part_7_5 part_7_6)))

theorem region_8 : Segment 616769 633883 1 0 (-8) 11612 :=
  part_8_0

theorem region_9 : Segment 633883 3000001 0 249 1 0 :=
  (@segment_join 633883 1813531 3000001 0 63 249 1 0 0 (@segment_join 633883 1223707 1813531 0 82 63 1 0 0 (@segment_join 633883 928795 1223707 0 116 82 1 0 0 (@segment_join 633883 732187 928795 0 69 116 1 0 0 part_9_0 (@segment_join 732187 830491 928795 69 94 116 1 0 0 part_9_1 part_9_2)) (@segment_join 928795 1027099 1223707 116 104 82 1 0 0 part_9_3 (@segment_join 1027099 1125403 1223707 104 63 82 1 0 0 part_9_4 part_9_5))) (@segment_join 1223707 1518619 1813531 82 122 63 1 0 0 (@segment_join 1223707 1322011 1518619 82 106 122 1 0 0 part_9_6 (@segment_join 1322011 1420315 1518619 106 105 122 1 0 0 part_9_7 part_9_8)) (@segment_join 1518619 1616923 1813531 122 55 63 1 0 0 part_9_9 (@segment_join 1616923 1715227 1813531 55 67 63 1 0 0 part_9_10 part_9_11)))) (@segment_join 1813531 2403355 3000001 63 184 249 1 0 0 (@segment_join 1813531 2108443 2403355 63 42 184 1 0 0 (@segment_join 1813531 1911835 2108443 63 59 42 1 0 0 part_9_12 (@segment_join 1911835 2010139 2108443 59 101 42 1 0 0 part_9_13 part_9_14)) (@segment_join 2108443 2206747 2403355 42 98 184 1 0 0 part_9_15 (@segment_join 2206747 2305051 2403355 98 158 184 1 0 0 part_9_16 part_9_17))) (@segment_join 2403355 2698267 3000001 184 158 249 1 0 0 (@segment_join 2403355 2501659 2698267 184 211 158 1 0 0 part_9_18 (@segment_join 2501659 2599963 2698267 211 125 158 1 0 0 part_9_19 part_9_20)) (@segment_join 2698267 2894875 3000001 158 148 249 1 0 0 (@segment_join 2698267 2796571 2894875 158 154 148 1 0 0 part_9_21 part_9_22) (@segment_join 2894875 2993179 3000001 148 224 249 1 0 0 part_9_23 part_9_24)))))

end Fujii.FiniteRace
