import Fujii.HardyHigh.Row0092Part00
import Fujii.HardyHigh.Row0092Part01
import Fujii.HardyHigh.Row0092Part02
import Fujii.HardyHigh.Row0092Part03
import Fujii.HardyHigh.Row0092Part04
import Fujii.HardyHigh.Row0092Part05
import Fujii.HardyHigh.Row0092Part06
import Fujii.HardyHigh.Row0092Part07
import Fujii.HardyHigh.Row0092Part08
import Fujii.HardyHigh.Row0092Part09
import Fujii.HardyHigh.Row0092Part10
import Fujii.HardyHigh.Row0092Part11
import Fujii.HardyHigh.Row0092Part12
import Fujii.HardyHigh.Row0092Part13
import Fujii.HardyHigh.Row0092Part14
import Fujii.HardyHigh.Row0092Part15
import Fujii.HardyHigh.Row0092Part16
import Fujii.HardyHigh.Row0092Part17
import Fujii.HardyHigh.Row0092Part18
import Fujii.HardyHigh.Row0092Part19
import Fujii.HardyHigh.Row0092Part20
import Fujii.HardyHigh.Row0092Part21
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
  ⟨highNodesPart00, Row0092Part00.lo⟩,
  ⟨highNodesPart01, Row0092Part01.lo⟩,
  ⟨highNodesPart02, Row0092Part02.lo⟩,
  ⟨highNodesPart03, Row0092Part03.lo⟩,
  ⟨highNodesPart04, Row0092Part04.lo⟩,
  ⟨highNodesPart05, Row0092Part05.lo⟩,
  ⟨highNodesPart06, Row0092Part06.lo⟩,
  ⟨highNodesPart07, Row0092Part07.lo⟩,
  ⟨highNodesPart08, Row0092Part08.lo⟩,
  ⟨highNodesPart09, Row0092Part09.lo⟩,
  ⟨highNodesPart10, Row0092Part10.lo⟩,
  ⟨highNodesPart11, Row0092Part11.lo⟩,
  ⟨highNodesPart12, Row0092Part12.lo⟩,
  ⟨highNodesPart13, Row0092Part13.lo⟩,
  ⟨highNodesPart14, Row0092Part14.lo⟩,
  ⟨highNodesPart15, Row0092Part15.lo⟩,
  ⟨highNodesPart16, Row0092Part16.lo⟩,
  ⟨highNodesPart17, Row0092Part17.lo⟩,
  ⟨highNodesPart18, Row0092Part18.lo⟩,
  ⟨highNodesPart19, Row0092Part19.lo⟩,
  ⟨highNodesPart20, Row0092Part20.lo⟩,
  ⟨highNodesPart21, Row0092Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x9eb47c43b5233e969248ca793bf9e9b8f13514a2290fd20948c71a33d4c42df386b09e6846a4df4024bb7982f82e6929bb3b6aebe5b51e12336fa7e33f4e2aacb3273a7a1327f9bf02e849895d14dd4d97259222a160b775d8bc1df3a43bf8e91788b8b215f85dc0e8ffa777521760293b6d8d6e5a1cd2b0cba3f3bab49c0a363cda9b955080574b424d7f12a40eb0f7fa5b5692e5f9905a7c36fb8d0d33a31a42bb434786e5340f38d61bdcc47ea4d09dacf900113474f06574e0820e4c7fc8fd41f197c912aff7500bd72432b6e4fd315c6bdf15a2f59fba769f098019a8f50a719cd97dc5f95c680fd9cca78b3ecdebae24cea9716734ce1ee743e522f519cec0f8e375eb880526bd9727f9f3244de803e2805125f4244e8f0947073f33b592b5ebb1b70e4f3015646c94bca4ae4da7f4eefd43f84977a51e0e2b7e499584fd197775515b44974f106af65c4ba28f8ca05d0bac29738c3216888e3175aaae5ad57e1c66f5c29e7a3cbcca74b181697ba8366054b835264006af655aeb28eb03e2991fe1da153d65ac275003a54c0a87a13e3f64c1c59ad4baa453e228d93b181648c670199f7e552d6d1603b29b65a0 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0092Part00.lo_sum,
    Row0092Part01.lo_sum,
    Row0092Part02.lo_sum,
    Row0092Part03.lo_sum,
    Row0092Part04.lo_sum,
    Row0092Part05.lo_sum,
    Row0092Part06.lo_sum,
    Row0092Part07.lo_sum,
    Row0092Part08.lo_sum,
    Row0092Part09.lo_sum,
    Row0092Part10.lo_sum,
    Row0092Part11.lo_sum,
    Row0092Part12.lo_sum,
    Row0092Part13.lo_sum,
    Row0092Part14.lo_sum,
    Row0092Part15.lo_sum,
    Row0092Part16.lo_sum,
    Row0092Part17.lo_sum,
    Row0092Part18.lo_sum,
    Row0092Part19.lo_sum,
    Row0092Part20.lo_sum,
    Row0092Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0092Part00.hi⟩,
  ⟨highNodesPart01, Row0092Part01.hi⟩,
  ⟨highNodesPart02, Row0092Part02.hi⟩,
  ⟨highNodesPart03, Row0092Part03.hi⟩,
  ⟨highNodesPart04, Row0092Part04.hi⟩,
  ⟨highNodesPart05, Row0092Part05.hi⟩,
  ⟨highNodesPart06, Row0092Part06.hi⟩,
  ⟨highNodesPart07, Row0092Part07.hi⟩,
  ⟨highNodesPart08, Row0092Part08.hi⟩,
  ⟨highNodesPart09, Row0092Part09.hi⟩,
  ⟨highNodesPart10, Row0092Part10.hi⟩,
  ⟨highNodesPart11, Row0092Part11.hi⟩,
  ⟨highNodesPart12, Row0092Part12.hi⟩,
  ⟨highNodesPart13, Row0092Part13.hi⟩,
  ⟨highNodesPart14, Row0092Part14.hi⟩,
  ⟨highNodesPart15, Row0092Part15.hi⟩,
  ⟨highNodesPart16, Row0092Part16.hi⟩,
  ⟨highNodesPart17, Row0092Part17.hi⟩,
  ⟨highNodesPart18, Row0092Part18.hi⟩,
  ⟨highNodesPart19, Row0092Part19.hi⟩,
  ⟨highNodesPart20, Row0092Part20.hi⟩,
  ⟨highNodesPart21, Row0092Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x9eb47c43b5233e969248ca793bf9e9b8f13514a2290fd20948c71a33d4c42df386b09e6846a4df4024bb7982f82e6929bb3b6aebe5b51e12336fa7e33f4e2aacb3273a7a1327f9bf02e849895d14dd4d97259222a160b775d8bc1df3a43bf8e91788b8b215f85dc0e8ffa777521760293b6d8d6e5a1cd2b0cba3f3bab49c0a363cda9b955080574b424d7f12a40eb0f7fa5b5692e5f9905a7c36fb8d0d33a31a42bb434786e5340f38d61bdcc47ea4d09dacf900113474f06574e0820e4c7fc8fd41f197c912aff7500bd72432b6e4fd315c6bdf15a2f59fba769f098019a8f50a719cd97dc5f95c680fd9cca78b3ecdebae24cea9716734ce1ee743e522f519cec0f8e375eb880526bd9727f9f3244de803e2805125f4244e8f0947073f33b592b5ebb1b70e4f3015646c94bca4ae4da7f4eefd43f84977a51e0e2b7e499584fd197775515b44974f106af65c4ba28f8ca05d0bac29738c3216888e3175aaae5ad57e1c66f5c29e7a3cbcca74b181697ba8366054b835264006af655aeb28eb03e2991fe1da153d65ac275003a54c0a87a13e3f64c1c59ad4baa453e228d93b181648c670199f7e552d6d1603b29b65a5 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0092Part00.hi_sum,
    Row0092Part01.hi_sum,
    Row0092Part02.hi_sum,
    Row0092Part03.hi_sum,
    Row0092Part04.hi_sum,
    Row0092Part05.hi_sum,
    Row0092Part06.hi_sum,
    Row0092Part07.hi_sum,
    Row0092Part08.hi_sum,
    Row0092Part09.hi_sum,
    Row0092Part10.hi_sum,
    Row0092Part11.hi_sum,
    Row0092Part12.hi_sum,
    Row0092Part13.hi_sum,
    Row0092Part14.hi_sum,
    Row0092Part15.hi_sum,
    Row0092Part16.hi_sum,
    Row0092Part17.hi_sum,
    Row0092Part18.hi_sum,
    Row0092Part19.hi_sum,
    Row0092Part20.hi_sum,
    Row0092Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (91 : Fin 1000) = true := by
  have hlo : (rowAt (91 : Fin 1000).val).lo = 0x9eb47c43b5233e969248ca793bf9e9b8f13514a2290fd20948c71a33d4c42df386b09e6846a4df4024bb7982f82e6929bb3b6aebe5b51e12336fa7e33f4e2aacb3273a7a1327f9bf02e849895d14dd4d97259222a160b775d8bc1df3a43bf8e91788b8b215f85dc0e8ffa777521760293b6d8d6e5a1cd2b0cba3f3bab49c0a363cda9b955080574b424d7f12a40eb0f7fa5b5692e5f9905a7c36fb8d0d33a31a42bb434786e5340f38d61bdcc47ea4d09dacf900113474f06574e0820e4c7fc8fd41f197c912aff7500bd72432b6e4fd315c6bdf15a2f59fba769f098019a8f50a719cd97dc5f95c680fd9cca78b3ecdebae24cea9716734ce1ee743e522f519cec0f8e375eb880526bd9727f9f3244de803e2805125f4244e8f0947073f33b592b5ebb1b70e4f3015646c94bca4ae4da7f4eefd43f84977a51e0e2b7e499584fd197775515b44974f106af65c4ba28f8ca05d0bac29738c3216888e3175aaae5ad57e1c66f5c29e7a3cbcca74b181697ba8366054b835264006af655aeb28eb03e2991fe1da153d65ac275003a54c0a87a13e3f64c1c59ad4baa453e228d93b181648c670199f7e552d6d1603b29b65a0 := by decide +kernel
  have hden : bracketDen (focusAt (91 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x9eb47c43b5233e969248ca793bf9e9b8f13514a2290fd20948c71a33d4c42df386b09e6846a4df4024bb7982f82e6929bb3b6aebe5b51e12336fa7e33f4e2aacb3273a7a1327f9bf02e849895d14dd4d97259222a160b775d8bc1df3a43bf8e91788b8b215f85dc0e8ffa777521760293b6d8d6e5a1cd2b0cba3f3bab49c0a363cda9b955080574b424d7f12a40eb0f7fa5b5692e5f9905a7c36fb8d0d33a31a42bb434786e5340f38d61bdcc47ea4d09dacf900113474f06574e0820e4c7fc8fd41f197c912aff7500bd72432b6e4fd315c6bdf15a2f59fba769f098019a8f50a719cd97dc5f95c680fd9cca78b3ecdebae24cea9716734ce1ee743e522f519cec0f8e375eb880526bd9727f9f3244de803e2805125f4244e8f0947073f33b592b5ebb1b70e4f3015646c94bca4ae4da7f4eefd43f84977a51e0e2b7e499584fd197775515b44974f106af65c4ba28f8ca05d0bac29738c3216888e3175aaae5ad57e1c66f5c29e7a3cbcca74b181697ba8366054b835264006af655aeb28eb03e2991fe1da153d65ac275003a54c0a87a13e3f64c1c59ad4baa453e228d93b181648c670199f7e552d6d1603b29b65a0 : ℤ) + 5 = 0x9eb47c43b5233e969248ca793bf9e9b8f13514a2290fd20948c71a33d4c42df386b09e6846a4df4024bb7982f82e6929bb3b6aebe5b51e12336fa7e33f4e2aacb3273a7a1327f9bf02e849895d14dd4d97259222a160b775d8bc1df3a43bf8e91788b8b215f85dc0e8ffa777521760293b6d8d6e5a1cd2b0cba3f3bab49c0a363cda9b955080574b424d7f12a40eb0f7fa5b5692e5f9905a7c36fb8d0d33a31a42bb434786e5340f38d61bdcc47ea4d09dacf900113474f06574e0820e4c7fc8fd41f197c912aff7500bd72432b6e4fd315c6bdf15a2f59fba769f098019a8f50a719cd97dc5f95c680fd9cca78b3ecdebae24cea9716734ce1ee743e522f519cec0f8e375eb880526bd9727f9f3244de803e2805125f4244e8f0947073f33b592b5ebb1b70e4f3015646c94bca4ae4da7f4eefd43f84977a51e0e2b7e499584fd197775515b44974f106af65c4ba28f8ca05d0bac29738c3216888e3175aaae5ad57e1c66f5c29e7a3cbcca74b181697ba8366054b835264006af655aeb28eb03e2991fe1da153d65ac275003a54c0a87a13e3f64c1c59ad4baa453e228d93b181648c670199f7e552d6d1603b29b65a5 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0092 :
    betaHardy (catalogLo (91 : Fin 1000)) * betaHardy (catalogHi (91 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
