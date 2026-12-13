import Fujii.HardyHigh.Row0029Part00
import Fujii.HardyHigh.Row0029Part01
import Fujii.HardyHigh.Row0029Part02
import Fujii.HardyHigh.Row0029Part03
import Fujii.HardyHigh.Row0029Part04
import Fujii.HardyHigh.Row0029Part05
import Fujii.HardyHigh.Row0029Part06
import Fujii.HardyHigh.Row0029Part07
import Fujii.HardyHigh.Row0029Part08
import Fujii.HardyHigh.Row0029Part09
import Fujii.HardyHigh.Row0029Part10
import Fujii.HardyHigh.Row0029Part11
import Fujii.HardyHigh.Row0029Part12
import Fujii.HardyHigh.Row0029Part13
import Fujii.HardyHigh.Row0029Part14
import Fujii.HardyHigh.Row0029Part15
import Fujii.HardyHigh.Row0029Part16
import Fujii.HardyHigh.Row0029Part17
import Fujii.HardyHigh.Row0029Part18
import Fujii.HardyHigh.Row0029Part19
import Fujii.HardyHigh.Row0029Part20
import Fujii.HardyHigh.Row0029Part21
import Fujii.SharpnessHardySignsNodesHigh
import Fujii.SharpnessHardySignsEndpoint
import Fujii.SharpnessHardySignsReplay

/-! The exact sign change at both original dyadic endpoints of one catalog row. -/
open Fujii.SharpnessHardySigns Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessZeroCatalog (betaHardy)
open Fujii.HardyHigh

namespace Fujii.HardyHigh
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def loBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0029Part00.lo⟩,
  ⟨highNodesPart01, Row0029Part01.lo⟩,
  ⟨highNodesPart02, Row0029Part02.lo⟩,
  ⟨highNodesPart03, Row0029Part03.lo⟩,
  ⟨highNodesPart04, Row0029Part04.lo⟩,
  ⟨highNodesPart05, Row0029Part05.lo⟩,
  ⟨highNodesPart06, Row0029Part06.lo⟩,
  ⟨highNodesPart07, Row0029Part07.lo⟩,
  ⟨highNodesPart08, Row0029Part08.lo⟩,
  ⟨highNodesPart09, Row0029Part09.lo⟩,
  ⟨highNodesPart10, Row0029Part10.lo⟩,
  ⟨highNodesPart11, Row0029Part11.lo⟩,
  ⟨highNodesPart12, Row0029Part12.lo⟩,
  ⟨highNodesPart13, Row0029Part13.lo⟩,
  ⟨highNodesPart14, Row0029Part14.lo⟩,
  ⟨highNodesPart15, Row0029Part15.lo⟩,
  ⟨highNodesPart16, Row0029Part16.lo⟩,
  ⟨highNodesPart17, Row0029Part17.lo⟩,
  ⟨highNodesPart18, Row0029Part18.lo⟩,
  ⟨highNodesPart19, Row0029Part19.lo⟩,
  ⟨highNodesPart20, Row0029Part20.lo⟩,
  ⟨highNodesPart21, Row0029Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x40f9e6508ec3d0231b8a450096f2c43125e0edab5eeddeb364e8e413187474b09abed7b7c4fff43ea4b2dad21e128e73330ee026f9d874579db2718b71dfcc6c5d7e39f14ac355af1e9c25444920b49ffa19cab4be61ab8d96d183413ed8c11e707a6e92aa3d800a265f156bd5a237e6f0419d1f4a8ea9a847f9adb501d783d482c3183534189755b277d21388a7ac7ef3e908ac474b3df245267063da0b5727224f738afc661ccef55211dc066bb8f0bd1b0b659b0a9a4811b8453a814fb9c22929904ee71334d7ba9900d3286445657d54ce64623b95b4c20e598b6285558e86d202d21b7c508972c5812e07c808cf7ce5007f4026eb8076f9f3be37d45c383893793559be684716626e7810db39b22d78b94424f67323fe62f953919408b99cb5be7de76228139f0bfffe26ccd28bde4b005debaf64bcd542552857dce796d8f7838b43c40fe4d4152ce79ec2fc8d224e070b476e144b09fcbed939700e1819ab43d08b3916c4d72467025480bc9d3e2854cdc3a1acdb27e2a72c2cfedb8114d4d809877736c4d1bdf92d0bbecf7abcd31b0dfdb0fd481d26a163c9ecc42a031d3b05b724173cbcb8dba7f980db299a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0029Part00.lo_sum,
    Row0029Part01.lo_sum,
    Row0029Part02.lo_sum,
    Row0029Part03.lo_sum,
    Row0029Part04.lo_sum,
    Row0029Part05.lo_sum,
    Row0029Part06.lo_sum,
    Row0029Part07.lo_sum,
    Row0029Part08.lo_sum,
    Row0029Part09.lo_sum,
    Row0029Part10.lo_sum,
    Row0029Part11.lo_sum,
    Row0029Part12.lo_sum,
    Row0029Part13.lo_sum,
    Row0029Part14.lo_sum,
    Row0029Part15.lo_sum,
    Row0029Part16.lo_sum,
    Row0029Part17.lo_sum,
    Row0029Part18.lo_sum,
    Row0029Part19.lo_sum,
    Row0029Part20.lo_sum,
    Row0029Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0029Part00.hi⟩,
  ⟨highNodesPart01, Row0029Part01.hi⟩,
  ⟨highNodesPart02, Row0029Part02.hi⟩,
  ⟨highNodesPart03, Row0029Part03.hi⟩,
  ⟨highNodesPart04, Row0029Part04.hi⟩,
  ⟨highNodesPart05, Row0029Part05.hi⟩,
  ⟨highNodesPart06, Row0029Part06.hi⟩,
  ⟨highNodesPart07, Row0029Part07.hi⟩,
  ⟨highNodesPart08, Row0029Part08.hi⟩,
  ⟨highNodesPart09, Row0029Part09.hi⟩,
  ⟨highNodesPart10, Row0029Part10.hi⟩,
  ⟨highNodesPart11, Row0029Part11.hi⟩,
  ⟨highNodesPart12, Row0029Part12.hi⟩,
  ⟨highNodesPart13, Row0029Part13.hi⟩,
  ⟨highNodesPart14, Row0029Part14.hi⟩,
  ⟨highNodesPart15, Row0029Part15.hi⟩,
  ⟨highNodesPart16, Row0029Part16.hi⟩,
  ⟨highNodesPart17, Row0029Part17.hi⟩,
  ⟨highNodesPart18, Row0029Part18.hi⟩,
  ⟨highNodesPart19, Row0029Part19.hi⟩,
  ⟨highNodesPart20, Row0029Part20.hi⟩,
  ⟨highNodesPart21, Row0029Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x40f9e6508ec3d0231b8a450096f2c43125e0edab5eeddeb364e8e413187474b09abed7b7c4fff43ea4b2dad21e128e73330ee026f9d874579db2718b71dfcc6c5d7e39f14ac355af1e9c25444920b49ffa19cab4be61ab8d96d183413ed8c11e707a6e92aa3d800a265f156bd5a237e6f0419d1f4a8ea9a847f9adb501d783d482c3183534189755b277d21388a7ac7ef3e908ac474b3df245267063da0b5727224f738afc661ccef55211dc066bb8f0bd1b0b659b0a9a4811b8453a814fb9c22929904ee71334d7ba9900d3286445657d54ce64623b95b4c20e598b6285558e86d202d21b7c508972c5812e07c808cf7ce5007f4026eb8076f9f3be37d45c383893793559be684716626e7810db39b22d78b94424f67323fe62f953919408b99cb5be7de76228139f0bfffe26ccd28bde4b005debaf64bcd542552857dce796d8f7838b43c40fe4d4152ce79ec2fc8d224e070b476e144b09fcbed939700e1819ab43d08b3916c4d72467025480bc9d3e2854cdc3a1acdb27e2a72c2cfedb8114d4d809877736c4d1bdf92d0bbecf7abcd31b0dfdb0fd481d26a163c9ecc42a031d3b05b724173cbcb8dba7f980db299f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0029Part00.hi_sum,
    Row0029Part01.hi_sum,
    Row0029Part02.hi_sum,
    Row0029Part03.hi_sum,
    Row0029Part04.hi_sum,
    Row0029Part05.hi_sum,
    Row0029Part06.hi_sum,
    Row0029Part07.hi_sum,
    Row0029Part08.hi_sum,
    Row0029Part09.hi_sum,
    Row0029Part10.hi_sum,
    Row0029Part11.hi_sum,
    Row0029Part12.hi_sum,
    Row0029Part13.hi_sum,
    Row0029Part14.hi_sum,
    Row0029Part15.hi_sum,
    Row0029Part16.hi_sum,
    Row0029Part17.hi_sum,
    Row0029Part18.hi_sum,
    Row0029Part19.hi_sum,
    Row0029Part20.hi_sum,
    Row0029Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (28 : Fin 1000) = true := by
  have hlo : (rowAt (28 : Fin 1000).val).lo = 0x40f9e6508ec3d0231b8a450096f2c43125e0edab5eeddeb364e8e413187474b09abed7b7c4fff43ea4b2dad21e128e73330ee026f9d874579db2718b71dfcc6c5d7e39f14ac355af1e9c25444920b49ffa19cab4be61ab8d96d183413ed8c11e707a6e92aa3d800a265f156bd5a237e6f0419d1f4a8ea9a847f9adb501d783d482c3183534189755b277d21388a7ac7ef3e908ac474b3df245267063da0b5727224f738afc661ccef55211dc066bb8f0bd1b0b659b0a9a4811b8453a814fb9c22929904ee71334d7ba9900d3286445657d54ce64623b95b4c20e598b6285558e86d202d21b7c508972c5812e07c808cf7ce5007f4026eb8076f9f3be37d45c383893793559be684716626e7810db39b22d78b94424f67323fe62f953919408b99cb5be7de76228139f0bfffe26ccd28bde4b005debaf64bcd542552857dce796d8f7838b43c40fe4d4152ce79ec2fc8d224e070b476e144b09fcbed939700e1819ab43d08b3916c4d72467025480bc9d3e2854cdc3a1acdb27e2a72c2cfedb8114d4d809877736c4d1bdf92d0bbecf7abcd31b0dfdb0fd481d26a163c9ecc42a031d3b05b724173cbcb8dba7f980db299a := by decide +kernel
  have hden : bracketDen (focusAt (28 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x40f9e6508ec3d0231b8a450096f2c43125e0edab5eeddeb364e8e413187474b09abed7b7c4fff43ea4b2dad21e128e73330ee026f9d874579db2718b71dfcc6c5d7e39f14ac355af1e9c25444920b49ffa19cab4be61ab8d96d183413ed8c11e707a6e92aa3d800a265f156bd5a237e6f0419d1f4a8ea9a847f9adb501d783d482c3183534189755b277d21388a7ac7ef3e908ac474b3df245267063da0b5727224f738afc661ccef55211dc066bb8f0bd1b0b659b0a9a4811b8453a814fb9c22929904ee71334d7ba9900d3286445657d54ce64623b95b4c20e598b6285558e86d202d21b7c508972c5812e07c808cf7ce5007f4026eb8076f9f3be37d45c383893793559be684716626e7810db39b22d78b94424f67323fe62f953919408b99cb5be7de76228139f0bfffe26ccd28bde4b005debaf64bcd542552857dce796d8f7838b43c40fe4d4152ce79ec2fc8d224e070b476e144b09fcbed939700e1819ab43d08b3916c4d72467025480bc9d3e2854cdc3a1acdb27e2a72c2cfedb8114d4d809877736c4d1bdf92d0bbecf7abcd31b0dfdb0fd481d26a163c9ecc42a031d3b05b724173cbcb8dba7f980db299a : ℤ) + 5 = 0x40f9e6508ec3d0231b8a450096f2c43125e0edab5eeddeb364e8e413187474b09abed7b7c4fff43ea4b2dad21e128e73330ee026f9d874579db2718b71dfcc6c5d7e39f14ac355af1e9c25444920b49ffa19cab4be61ab8d96d183413ed8c11e707a6e92aa3d800a265f156bd5a237e6f0419d1f4a8ea9a847f9adb501d783d482c3183534189755b277d21388a7ac7ef3e908ac474b3df245267063da0b5727224f738afc661ccef55211dc066bb8f0bd1b0b659b0a9a4811b8453a814fb9c22929904ee71334d7ba9900d3286445657d54ce64623b95b4c20e598b6285558e86d202d21b7c508972c5812e07c808cf7ce5007f4026eb8076f9f3be37d45c383893793559be684716626e7810db39b22d78b94424f67323fe62f953919408b99cb5be7de76228139f0bfffe26ccd28bde4b005debaf64bcd542552857dce796d8f7838b43c40fe4d4152ce79ec2fc8d224e070b476e144b09fcbed939700e1819ab43d08b3916c4d72467025480bc9d3e2854cdc3a1acdb27e2a72c2cfedb8114d4d809877736c4d1bdf92d0bbecf7abcd31b0dfdb0fd481d26a163c9ecc42a031d3b05b724173cbcb8dba7f980db299f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0029 :
    betaHardy (catalogLo (28 : Fin 1000)) * betaHardy (catalogHi (28 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
