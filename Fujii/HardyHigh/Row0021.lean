import Fujii.HardyHigh.Row0021Part00
import Fujii.HardyHigh.Row0021Part01
import Fujii.HardyHigh.Row0021Part02
import Fujii.HardyHigh.Row0021Part03
import Fujii.HardyHigh.Row0021Part04
import Fujii.HardyHigh.Row0021Part05
import Fujii.HardyHigh.Row0021Part06
import Fujii.HardyHigh.Row0021Part07
import Fujii.HardyHigh.Row0021Part08
import Fujii.HardyHigh.Row0021Part09
import Fujii.HardyHigh.Row0021Part10
import Fujii.HardyHigh.Row0021Part11
import Fujii.HardyHigh.Row0021Part12
import Fujii.HardyHigh.Row0021Part13
import Fujii.HardyHigh.Row0021Part14
import Fujii.HardyHigh.Row0021Part15
import Fujii.HardyHigh.Row0021Part16
import Fujii.HardyHigh.Row0021Part17
import Fujii.HardyHigh.Row0021Part18
import Fujii.HardyHigh.Row0021Part19
import Fujii.HardyHigh.Row0021Part20
import Fujii.HardyHigh.Row0021Part21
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
  ⟨highNodesPart00, Row0021Part00.lo⟩,
  ⟨highNodesPart01, Row0021Part01.lo⟩,
  ⟨highNodesPart02, Row0021Part02.lo⟩,
  ⟨highNodesPart03, Row0021Part03.lo⟩,
  ⟨highNodesPart04, Row0021Part04.lo⟩,
  ⟨highNodesPart05, Row0021Part05.lo⟩,
  ⟨highNodesPart06, Row0021Part06.lo⟩,
  ⟨highNodesPart07, Row0021Part07.lo⟩,
  ⟨highNodesPart08, Row0021Part08.lo⟩,
  ⟨highNodesPart09, Row0021Part09.lo⟩,
  ⟨highNodesPart10, Row0021Part10.lo⟩,
  ⟨highNodesPart11, Row0021Part11.lo⟩,
  ⟨highNodesPart12, Row0021Part12.lo⟩,
  ⟨highNodesPart13, Row0021Part13.lo⟩,
  ⟨highNodesPart14, Row0021Part14.lo⟩,
  ⟨highNodesPart15, Row0021Part15.lo⟩,
  ⟨highNodesPart16, Row0021Part16.lo⟩,
  ⟨highNodesPart17, Row0021Part17.lo⟩,
  ⟨highNodesPart18, Row0021Part18.lo⟩,
  ⟨highNodesPart19, Row0021Part19.lo⟩,
  ⟨highNodesPart20, Row0021Part20.lo⟩,
  ⟨highNodesPart21, Row0021Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x33afa3d20e14218d6e8f4020eeb85c23a2df071f95a9a1bd930c897ade3b08416db9184ec7d326faebf233d8166c8085d2ad5dba426a60397503fa04ad528591fe283ebf3c4c600b7d11b37e99350bb2d17abdcf5782925787e8800a864540579e8d9bdfb66e6f6c06f4df6a6114e373214acb3bcd7b133d216b1832631ab7bd17d489bbb558bf29a2fe044c47aeaed3aaa70580a04444e77457301af5df680979d330e89f1c9627df550b83b6f3ab36a04dcd96c33d14f9f2c741158012bcf57ab68cd62bb96a922621c277ffdd4adf40e1f61ecfe4c33c05a3631d161c19738d53831a4c05129bed30922a338d671717c898239092dc68e7453207f6edfe3a2d2423d7ad25287d4528d9caa9608f5fc328b967487a76e45f9a476bb5c2d93ab968c9d6362ce1d16930718a0d6e6ff5da2f545f1e4e8f84419d04771a46c1819697224e3157affc7f825428f7a3718348671acc2978134cf23bf7e659b207a93e0f0c257240479a598f6de8edb12dfb0048329584acbbde08aad10c77be0484694675a1f5d062522e1e6b6cfe9611e76d065848abb9d6e5b6b5dbf65700f4379caf10f482a11d662187b4cbdb08417d39 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0021Part00.lo_sum,
    Row0021Part01.lo_sum,
    Row0021Part02.lo_sum,
    Row0021Part03.lo_sum,
    Row0021Part04.lo_sum,
    Row0021Part05.lo_sum,
    Row0021Part06.lo_sum,
    Row0021Part07.lo_sum,
    Row0021Part08.lo_sum,
    Row0021Part09.lo_sum,
    Row0021Part10.lo_sum,
    Row0021Part11.lo_sum,
    Row0021Part12.lo_sum,
    Row0021Part13.lo_sum,
    Row0021Part14.lo_sum,
    Row0021Part15.lo_sum,
    Row0021Part16.lo_sum,
    Row0021Part17.lo_sum,
    Row0021Part18.lo_sum,
    Row0021Part19.lo_sum,
    Row0021Part20.lo_sum,
    Row0021Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0021Part00.hi⟩,
  ⟨highNodesPart01, Row0021Part01.hi⟩,
  ⟨highNodesPart02, Row0021Part02.hi⟩,
  ⟨highNodesPart03, Row0021Part03.hi⟩,
  ⟨highNodesPart04, Row0021Part04.hi⟩,
  ⟨highNodesPart05, Row0021Part05.hi⟩,
  ⟨highNodesPart06, Row0021Part06.hi⟩,
  ⟨highNodesPart07, Row0021Part07.hi⟩,
  ⟨highNodesPart08, Row0021Part08.hi⟩,
  ⟨highNodesPart09, Row0021Part09.hi⟩,
  ⟨highNodesPart10, Row0021Part10.hi⟩,
  ⟨highNodesPart11, Row0021Part11.hi⟩,
  ⟨highNodesPart12, Row0021Part12.hi⟩,
  ⟨highNodesPart13, Row0021Part13.hi⟩,
  ⟨highNodesPart14, Row0021Part14.hi⟩,
  ⟨highNodesPart15, Row0021Part15.hi⟩,
  ⟨highNodesPart16, Row0021Part16.hi⟩,
  ⟨highNodesPart17, Row0021Part17.hi⟩,
  ⟨highNodesPart18, Row0021Part18.hi⟩,
  ⟨highNodesPart19, Row0021Part19.hi⟩,
  ⟨highNodesPart20, Row0021Part20.hi⟩,
  ⟨highNodesPart21, Row0021Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x33afa3d20e14218d6e8f4020eeb85c23a2df071f95a9a1bd930c897ade3b08416db9184ec7d326faebf233d8166c8085d2ad5dba426a60397503fa04ad528591fe283ebf3c4c600b7d11b37e99350bb2d17abdcf5782925787e8800a864540579e8d9bdfb66e6f6c06f4df6a6114e373214acb3bcd7b133d216b1832631ab7bd17d489bbb558bf29a2fe044c47aeaed3aaa70580a04444e77457301af5df680979d330e89f1c9627df550b83b6f3ab36a04dcd96c33d14f9f2c741158012bcf57ab68cd62bb96a922621c277ffdd4adf40e1f61ecfe4c33c05a3631d161c19738d53831a4c05129bed30922a338d671717c898239092dc68e7453207f6edfe3a2d2423d7ad25287d4528d9caa9608f5fc328b967487a76e45f9a476bb5c2d93ab968c9d6362ce1d16930718a0d6e6ff5da2f545f1e4e8f84419d04771a46c1819697224e3157affc7f825428f7a3718348671acc2978134cf23bf7e659b207a93e0f0c257240479a598f6de8edb12dfb0048329584acbbde08aad10c77be0484694675a1f5d062522e1e6b6cfe9611e76d065848abb9d6e5b6b5dbf65700f4379caf10f482a11d662187b4cbdb08417d3e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0021Part00.hi_sum,
    Row0021Part01.hi_sum,
    Row0021Part02.hi_sum,
    Row0021Part03.hi_sum,
    Row0021Part04.hi_sum,
    Row0021Part05.hi_sum,
    Row0021Part06.hi_sum,
    Row0021Part07.hi_sum,
    Row0021Part08.hi_sum,
    Row0021Part09.hi_sum,
    Row0021Part10.hi_sum,
    Row0021Part11.hi_sum,
    Row0021Part12.hi_sum,
    Row0021Part13.hi_sum,
    Row0021Part14.hi_sum,
    Row0021Part15.hi_sum,
    Row0021Part16.hi_sum,
    Row0021Part17.hi_sum,
    Row0021Part18.hi_sum,
    Row0021Part19.hi_sum,
    Row0021Part20.hi_sum,
    Row0021Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (20 : Fin 1000) = true := by
  have hlo : (rowAt (20 : Fin 1000).val).lo = 0x33afa3d20e14218d6e8f4020eeb85c23a2df071f95a9a1bd930c897ade3b08416db9184ec7d326faebf233d8166c8085d2ad5dba426a60397503fa04ad528591fe283ebf3c4c600b7d11b37e99350bb2d17abdcf5782925787e8800a864540579e8d9bdfb66e6f6c06f4df6a6114e373214acb3bcd7b133d216b1832631ab7bd17d489bbb558bf29a2fe044c47aeaed3aaa70580a04444e77457301af5df680979d330e89f1c9627df550b83b6f3ab36a04dcd96c33d14f9f2c741158012bcf57ab68cd62bb96a922621c277ffdd4adf40e1f61ecfe4c33c05a3631d161c19738d53831a4c05129bed30922a338d671717c898239092dc68e7453207f6edfe3a2d2423d7ad25287d4528d9caa9608f5fc328b967487a76e45f9a476bb5c2d93ab968c9d6362ce1d16930718a0d6e6ff5da2f545f1e4e8f84419d04771a46c1819697224e3157affc7f825428f7a3718348671acc2978134cf23bf7e659b207a93e0f0c257240479a598f6de8edb12dfb0048329584acbbde08aad10c77be0484694675a1f5d062522e1e6b6cfe9611e76d065848abb9d6e5b6b5dbf65700f4379caf10f482a11d662187b4cbdb08417d39 := by decide +kernel
  have hden : bracketDen (focusAt (20 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x33afa3d20e14218d6e8f4020eeb85c23a2df071f95a9a1bd930c897ade3b08416db9184ec7d326faebf233d8166c8085d2ad5dba426a60397503fa04ad528591fe283ebf3c4c600b7d11b37e99350bb2d17abdcf5782925787e8800a864540579e8d9bdfb66e6f6c06f4df6a6114e373214acb3bcd7b133d216b1832631ab7bd17d489bbb558bf29a2fe044c47aeaed3aaa70580a04444e77457301af5df680979d330e89f1c9627df550b83b6f3ab36a04dcd96c33d14f9f2c741158012bcf57ab68cd62bb96a922621c277ffdd4adf40e1f61ecfe4c33c05a3631d161c19738d53831a4c05129bed30922a338d671717c898239092dc68e7453207f6edfe3a2d2423d7ad25287d4528d9caa9608f5fc328b967487a76e45f9a476bb5c2d93ab968c9d6362ce1d16930718a0d6e6ff5da2f545f1e4e8f84419d04771a46c1819697224e3157affc7f825428f7a3718348671acc2978134cf23bf7e659b207a93e0f0c257240479a598f6de8edb12dfb0048329584acbbde08aad10c77be0484694675a1f5d062522e1e6b6cfe9611e76d065848abb9d6e5b6b5dbf65700f4379caf10f482a11d662187b4cbdb08417d39 : ℤ) + 5 = 0x33afa3d20e14218d6e8f4020eeb85c23a2df071f95a9a1bd930c897ade3b08416db9184ec7d326faebf233d8166c8085d2ad5dba426a60397503fa04ad528591fe283ebf3c4c600b7d11b37e99350bb2d17abdcf5782925787e8800a864540579e8d9bdfb66e6f6c06f4df6a6114e373214acb3bcd7b133d216b1832631ab7bd17d489bbb558bf29a2fe044c47aeaed3aaa70580a04444e77457301af5df680979d330e89f1c9627df550b83b6f3ab36a04dcd96c33d14f9f2c741158012bcf57ab68cd62bb96a922621c277ffdd4adf40e1f61ecfe4c33c05a3631d161c19738d53831a4c05129bed30922a338d671717c898239092dc68e7453207f6edfe3a2d2423d7ad25287d4528d9caa9608f5fc328b967487a76e45f9a476bb5c2d93ab968c9d6362ce1d16930718a0d6e6ff5da2f545f1e4e8f84419d04771a46c1819697224e3157affc7f825428f7a3718348671acc2978134cf23bf7e659b207a93e0f0c257240479a598f6de8edb12dfb0048329584acbbde08aad10c77be0484694675a1f5d062522e1e6b6cfe9611e76d065848abb9d6e5b6b5dbf65700f4379caf10f482a11d662187b4cbdb08417d3e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0021 :
    betaHardy (catalogLo (20 : Fin 1000)) * betaHardy (catalogHi (20 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
