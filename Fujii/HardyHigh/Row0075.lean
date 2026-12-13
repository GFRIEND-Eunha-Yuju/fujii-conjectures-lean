import Fujii.HardyHigh.Row0075Part00
import Fujii.HardyHigh.Row0075Part01
import Fujii.HardyHigh.Row0075Part02
import Fujii.HardyHigh.Row0075Part03
import Fujii.HardyHigh.Row0075Part04
import Fujii.HardyHigh.Row0075Part05
import Fujii.HardyHigh.Row0075Part06
import Fujii.HardyHigh.Row0075Part07
import Fujii.HardyHigh.Row0075Part08
import Fujii.HardyHigh.Row0075Part09
import Fujii.HardyHigh.Row0075Part10
import Fujii.HardyHigh.Row0075Part11
import Fujii.HardyHigh.Row0075Part12
import Fujii.HardyHigh.Row0075Part13
import Fujii.HardyHigh.Row0075Part14
import Fujii.HardyHigh.Row0075Part15
import Fujii.HardyHigh.Row0075Part16
import Fujii.HardyHigh.Row0075Part17
import Fujii.HardyHigh.Row0075Part18
import Fujii.HardyHigh.Row0075Part19
import Fujii.HardyHigh.Row0075Part20
import Fujii.HardyHigh.Row0075Part21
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
  ⟨highNodesPart00, Row0075Part00.lo⟩,
  ⟨highNodesPart01, Row0075Part01.lo⟩,
  ⟨highNodesPart02, Row0075Part02.lo⟩,
  ⟨highNodesPart03, Row0075Part03.lo⟩,
  ⟨highNodesPart04, Row0075Part04.lo⟩,
  ⟨highNodesPart05, Row0075Part05.lo⟩,
  ⟨highNodesPart06, Row0075Part06.lo⟩,
  ⟨highNodesPart07, Row0075Part07.lo⟩,
  ⟨highNodesPart08, Row0075Part08.lo⟩,
  ⟨highNodesPart09, Row0075Part09.lo⟩,
  ⟨highNodesPart10, Row0075Part10.lo⟩,
  ⟨highNodesPart11, Row0075Part11.lo⟩,
  ⟨highNodesPart12, Row0075Part12.lo⟩,
  ⟨highNodesPart13, Row0075Part13.lo⟩,
  ⟨highNodesPart14, Row0075Part14.lo⟩,
  ⟨highNodesPart15, Row0075Part15.lo⟩,
  ⟨highNodesPart16, Row0075Part16.lo⟩,
  ⟨highNodesPart17, Row0075Part17.lo⟩,
  ⟨highNodesPart18, Row0075Part18.lo⟩,
  ⟨highNodesPart19, Row0075Part19.lo⟩,
  ⟨highNodesPart20, Row0075Part20.lo⟩,
  ⟨highNodesPart21, Row0075Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x877da7829b640c95b675c7fa34e233e751360f77195bf7cd3a7addfa01a8ff5b1a9aa9e22e56ba9577cb1ac4ede1d6a63337e47fc74122d3148854f93e5e22abab0dd3862ce5e74cbaf938bfbdb8615f30875481f1f4a51d5568a0b1f1e34b6fadd9f7feecf0c9d6f24d0c106362eec2e2b73a8e46f99d48a0cf98a76b4ae7fc56669e71fdb01efa6972bfb8b139d0c7f97faf90fef1c838cadca62d7815cec88730998892f978f0e13fcd8fdec24bbad796ddda3ae04b0dead6cff9022216e3e18cd24992c7195c7a31912373c21857d74d4e0d27afb6d04983e92dab4bfee36541690a2d49a2f1eb39a74f6d64127440b9f937d0940ad298fa2987f4909edc08b35e6b7f394e67578baf330f6ae1b9f8dcfb67fd06cc9739c14576ec33cd1ad6edd4bdf006d3072799a00bfcce04e25a9e95ab820aee74ba5d524f3b06a3d9da823725ae149297bf36cd283a8275b232cbe77a827de58f48940078dd44b6f87e044bd78d8270279fb064bd1e51992c211e57a3f5198527ea9833284a793e080eee7dab49273239a708858546e2de3dff99a96643c0646cb3ed8ba660bce1153485fb41ecc7199e26a9d015a35e2d7fd6 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0075Part00.lo_sum,
    Row0075Part01.lo_sum,
    Row0075Part02.lo_sum,
    Row0075Part03.lo_sum,
    Row0075Part04.lo_sum,
    Row0075Part05.lo_sum,
    Row0075Part06.lo_sum,
    Row0075Part07.lo_sum,
    Row0075Part08.lo_sum,
    Row0075Part09.lo_sum,
    Row0075Part10.lo_sum,
    Row0075Part11.lo_sum,
    Row0075Part12.lo_sum,
    Row0075Part13.lo_sum,
    Row0075Part14.lo_sum,
    Row0075Part15.lo_sum,
    Row0075Part16.lo_sum,
    Row0075Part17.lo_sum,
    Row0075Part18.lo_sum,
    Row0075Part19.lo_sum,
    Row0075Part20.lo_sum,
    Row0075Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0075Part00.hi⟩,
  ⟨highNodesPart01, Row0075Part01.hi⟩,
  ⟨highNodesPart02, Row0075Part02.hi⟩,
  ⟨highNodesPart03, Row0075Part03.hi⟩,
  ⟨highNodesPart04, Row0075Part04.hi⟩,
  ⟨highNodesPart05, Row0075Part05.hi⟩,
  ⟨highNodesPart06, Row0075Part06.hi⟩,
  ⟨highNodesPart07, Row0075Part07.hi⟩,
  ⟨highNodesPart08, Row0075Part08.hi⟩,
  ⟨highNodesPart09, Row0075Part09.hi⟩,
  ⟨highNodesPart10, Row0075Part10.hi⟩,
  ⟨highNodesPart11, Row0075Part11.hi⟩,
  ⟨highNodesPart12, Row0075Part12.hi⟩,
  ⟨highNodesPart13, Row0075Part13.hi⟩,
  ⟨highNodesPart14, Row0075Part14.hi⟩,
  ⟨highNodesPart15, Row0075Part15.hi⟩,
  ⟨highNodesPart16, Row0075Part16.hi⟩,
  ⟨highNodesPart17, Row0075Part17.hi⟩,
  ⟨highNodesPart18, Row0075Part18.hi⟩,
  ⟨highNodesPart19, Row0075Part19.hi⟩,
  ⟨highNodesPart20, Row0075Part20.hi⟩,
  ⟨highNodesPart21, Row0075Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x877da7829b640c95b675c7fa34e233e751360f77195bf7cd3a7addfa01a8ff5b1a9aa9e22e56ba9577cb1ac4ede1d6a63337e47fc74122d3148854f93e5e22abab0dd3862ce5e74cbaf938bfbdb8615f30875481f1f4a51d5568a0b1f1e34b6fadd9f7feecf0c9d6f24d0c106362eec2e2b73a8e46f99d48a0cf98a76b4ae7fc56669e71fdb01efa6972bfb8b139d0c7f97faf90fef1c838cadca62d7815cec88730998892f978f0e13fcd8fdec24bbad796ddda3ae04b0dead6cff9022216e3e18cd24992c7195c7a31912373c21857d74d4e0d27afb6d04983e92dab4bfee36541690a2d49a2f1eb39a74f6d64127440b9f937d0940ad298fa2987f4909edc08b35e6b7f394e67578baf330f6ae1b9f8dcfb67fd06cc9739c14576ec33cd1ad6edd4bdf006d3072799a00bfcce04e25a9e95ab820aee74ba5d524f3b06a3d9da823725ae149297bf36cd283a8275b232cbe77a827de58f48940078dd44b6f87e044bd78d8270279fb064bd1e51992c211e57a3f5198527ea9833284a793e080eee7dab49273239a708858546e2de3dff99a96643c0646cb3ed8ba660bce1153485fb41ecc7199e26a9d015a35e2d7fdb (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0075Part00.hi_sum,
    Row0075Part01.hi_sum,
    Row0075Part02.hi_sum,
    Row0075Part03.hi_sum,
    Row0075Part04.hi_sum,
    Row0075Part05.hi_sum,
    Row0075Part06.hi_sum,
    Row0075Part07.hi_sum,
    Row0075Part08.hi_sum,
    Row0075Part09.hi_sum,
    Row0075Part10.hi_sum,
    Row0075Part11.hi_sum,
    Row0075Part12.hi_sum,
    Row0075Part13.hi_sum,
    Row0075Part14.hi_sum,
    Row0075Part15.hi_sum,
    Row0075Part16.hi_sum,
    Row0075Part17.hi_sum,
    Row0075Part18.hi_sum,
    Row0075Part19.hi_sum,
    Row0075Part20.hi_sum,
    Row0075Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (74 : Fin 1000) = true := by
  have hlo : (rowAt (74 : Fin 1000).val).lo = 0x877da7829b640c95b675c7fa34e233e751360f77195bf7cd3a7addfa01a8ff5b1a9aa9e22e56ba9577cb1ac4ede1d6a63337e47fc74122d3148854f93e5e22abab0dd3862ce5e74cbaf938bfbdb8615f30875481f1f4a51d5568a0b1f1e34b6fadd9f7feecf0c9d6f24d0c106362eec2e2b73a8e46f99d48a0cf98a76b4ae7fc56669e71fdb01efa6972bfb8b139d0c7f97faf90fef1c838cadca62d7815cec88730998892f978f0e13fcd8fdec24bbad796ddda3ae04b0dead6cff9022216e3e18cd24992c7195c7a31912373c21857d74d4e0d27afb6d04983e92dab4bfee36541690a2d49a2f1eb39a74f6d64127440b9f937d0940ad298fa2987f4909edc08b35e6b7f394e67578baf330f6ae1b9f8dcfb67fd06cc9739c14576ec33cd1ad6edd4bdf006d3072799a00bfcce04e25a9e95ab820aee74ba5d524f3b06a3d9da823725ae149297bf36cd283a8275b232cbe77a827de58f48940078dd44b6f87e044bd78d8270279fb064bd1e51992c211e57a3f5198527ea9833284a793e080eee7dab49273239a708858546e2de3dff99a96643c0646cb3ed8ba660bce1153485fb41ecc7199e26a9d015a35e2d7fd6 := by decide +kernel
  have hden : bracketDen (focusAt (74 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x877da7829b640c95b675c7fa34e233e751360f77195bf7cd3a7addfa01a8ff5b1a9aa9e22e56ba9577cb1ac4ede1d6a63337e47fc74122d3148854f93e5e22abab0dd3862ce5e74cbaf938bfbdb8615f30875481f1f4a51d5568a0b1f1e34b6fadd9f7feecf0c9d6f24d0c106362eec2e2b73a8e46f99d48a0cf98a76b4ae7fc56669e71fdb01efa6972bfb8b139d0c7f97faf90fef1c838cadca62d7815cec88730998892f978f0e13fcd8fdec24bbad796ddda3ae04b0dead6cff9022216e3e18cd24992c7195c7a31912373c21857d74d4e0d27afb6d04983e92dab4bfee36541690a2d49a2f1eb39a74f6d64127440b9f937d0940ad298fa2987f4909edc08b35e6b7f394e67578baf330f6ae1b9f8dcfb67fd06cc9739c14576ec33cd1ad6edd4bdf006d3072799a00bfcce04e25a9e95ab820aee74ba5d524f3b06a3d9da823725ae149297bf36cd283a8275b232cbe77a827de58f48940078dd44b6f87e044bd78d8270279fb064bd1e51992c211e57a3f5198527ea9833284a793e080eee7dab49273239a708858546e2de3dff99a96643c0646cb3ed8ba660bce1153485fb41ecc7199e26a9d015a35e2d7fd6 : ℤ) + 5 = 0x877da7829b640c95b675c7fa34e233e751360f77195bf7cd3a7addfa01a8ff5b1a9aa9e22e56ba9577cb1ac4ede1d6a63337e47fc74122d3148854f93e5e22abab0dd3862ce5e74cbaf938bfbdb8615f30875481f1f4a51d5568a0b1f1e34b6fadd9f7feecf0c9d6f24d0c106362eec2e2b73a8e46f99d48a0cf98a76b4ae7fc56669e71fdb01efa6972bfb8b139d0c7f97faf90fef1c838cadca62d7815cec88730998892f978f0e13fcd8fdec24bbad796ddda3ae04b0dead6cff9022216e3e18cd24992c7195c7a31912373c21857d74d4e0d27afb6d04983e92dab4bfee36541690a2d49a2f1eb39a74f6d64127440b9f937d0940ad298fa2987f4909edc08b35e6b7f394e67578baf330f6ae1b9f8dcfb67fd06cc9739c14576ec33cd1ad6edd4bdf006d3072799a00bfcce04e25a9e95ab820aee74ba5d524f3b06a3d9da823725ae149297bf36cd283a8275b232cbe77a827de58f48940078dd44b6f87e044bd78d8270279fb064bd1e51992c211e57a3f5198527ea9833284a793e080eee7dab49273239a708858546e2de3dff99a96643c0646cb3ed8ba660bce1153485fb41ecc7199e26a9d015a35e2d7fdb by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0075 :
    betaHardy (catalogLo (74 : Fin 1000)) * betaHardy (catalogHi (74 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
