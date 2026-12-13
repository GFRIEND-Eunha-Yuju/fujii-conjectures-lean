import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_463 : Segment 463 1487 0 6 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_1487 : Segment 1487 2511 6 7 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_2511 : Segment 2511 3535 7 7 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_3535 : Segment 3535 4559 7 8 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_4559 : Segment 4559 5583 8 14 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_5583 : Segment 5583 6607 14 12 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_6607 : Segment 6607 7631 12 11 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_7631 : Segment 7631 8655 11 6 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_8655 : Segment 8655 9679 6 7 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_9679 : Segment 9679 10703 7 17 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_10703 : Segment 10703 11727 17 18 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_11727 : Segment 11727 12751 18 14 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_12751 : Segment 12751 13775 14 14 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_13775 : Segment 13775 14799 14 15 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_14799 : Segment 14799 15823 15 19 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_15823 : Segment 15823 16847 19 21 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_16847 : Segment 16847 17871 21 29 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_17871 : Segment 17871 18895 29 18 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_18895 : Segment 18895 19919 18 12 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_19919 : Segment 19919 20943 12 12 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_20943 : Segment 20943 21967 12 18 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_21967 : Segment 21967 22991 18 20 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_22991 : Segment 22991 24015 20 13 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_24015 : Segment 24015 25039 13 15 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_25039 : Segment 25039 26063 15 9 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_26063 : Segment 26063 26833 9 1 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_3_0 : Segment 463 26833 0 1 1 0 :=
  (@segment_join 463 13775 26833 0 14 1 1 0 0 (@segment_join 463 6607 13775 0 12 14 1 0 0 (@segment_join 463 3535 6607 0 7 12 1 0 0 (@segment_join 463 1487 3535 0 6 7 1 0 0 block_463 (@segment_join 1487 2511 3535 6 7 7 1 0 0 block_1487 block_2511)) (@segment_join 3535 4559 6607 7 8 12 1 0 0 block_3535 (@segment_join 4559 5583 6607 8 14 12 1 0 0 block_4559 block_5583))) (@segment_join 6607 9679 13775 12 7 14 1 0 0 (@segment_join 6607 7631 9679 12 11 7 1 0 0 block_6607 (@segment_join 7631 8655 9679 11 6 7 1 0 0 block_7631 block_8655)) (@segment_join 9679 11727 13775 7 18 14 1 0 0 (@segment_join 9679 10703 11727 7 17 18 1 0 0 block_9679 block_10703) (@segment_join 11727 12751 13775 18 14 14 1 0 0 block_11727 block_12751)))) (@segment_join 13775 19919 26833 14 12 1 1 0 0 (@segment_join 13775 16847 19919 14 21 12 1 0 0 (@segment_join 13775 14799 16847 14 15 21 1 0 0 block_13775 (@segment_join 14799 15823 16847 15 19 21 1 0 0 block_14799 block_15823)) (@segment_join 16847 17871 19919 21 29 12 1 0 0 block_16847 (@segment_join 17871 18895 19919 29 18 12 1 0 0 block_17871 block_18895))) (@segment_join 19919 22991 26833 12 20 1 1 0 0 (@segment_join 19919 20943 22991 12 12 20 1 0 0 block_19919 (@segment_join 20943 21967 22991 12 18 20 1 0 0 block_20943 block_21967)) (@segment_join 22991 25039 26833 20 15 1 1 0 0 (@segment_join 22991 24015 25039 20 13 15 1 0 0 block_22991 block_24015) (@segment_join 25039 26063 26833 15 9 1 1 0 0 block_25039 block_26063)))))

end Fujii.FiniteRace
