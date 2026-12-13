import Fujii.HardyHigh.Row0018Part00
import Fujii.HardyHigh.Row0018Part01
import Fujii.HardyHigh.Row0018Part02
import Fujii.HardyHigh.Row0018Part03
import Fujii.HardyHigh.Row0018Part04
import Fujii.HardyHigh.Row0018Part05
import Fujii.HardyHigh.Row0018Part06
import Fujii.HardyHigh.Row0018Part07
import Fujii.HardyHigh.Row0018Part08
import Fujii.HardyHigh.Row0018Part09
import Fujii.HardyHigh.Row0018Part10
import Fujii.HardyHigh.Row0018Part11
import Fujii.HardyHigh.Row0018Part12
import Fujii.HardyHigh.Row0018Part13
import Fujii.HardyHigh.Row0018Part14
import Fujii.HardyHigh.Row0018Part15
import Fujii.HardyHigh.Row0018Part16
import Fujii.HardyHigh.Row0018Part17
import Fujii.HardyHigh.Row0018Part18
import Fujii.HardyHigh.Row0018Part19
import Fujii.HardyHigh.Row0018Part20
import Fujii.HardyHigh.Row0018Part21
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
  ⟨highNodesPart00, Row0018Part00.lo⟩,
  ⟨highNodesPart01, Row0018Part01.lo⟩,
  ⟨highNodesPart02, Row0018Part02.lo⟩,
  ⟨highNodesPart03, Row0018Part03.lo⟩,
  ⟨highNodesPart04, Row0018Part04.lo⟩,
  ⟨highNodesPart05, Row0018Part05.lo⟩,
  ⟨highNodesPart06, Row0018Part06.lo⟩,
  ⟨highNodesPart07, Row0018Part07.lo⟩,
  ⟨highNodesPart08, Row0018Part08.lo⟩,
  ⟨highNodesPart09, Row0018Part09.lo⟩,
  ⟨highNodesPart10, Row0018Part10.lo⟩,
  ⟨highNodesPart11, Row0018Part11.lo⟩,
  ⟨highNodesPart12, Row0018Part12.lo⟩,
  ⟨highNodesPart13, Row0018Part13.lo⟩,
  ⟨highNodesPart14, Row0018Part14.lo⟩,
  ⟨highNodesPart15, Row0018Part15.lo⟩,
  ⟨highNodesPart16, Row0018Part16.lo⟩,
  ⟨highNodesPart17, Row0018Part17.lo⟩,
  ⟨highNodesPart18, Row0018Part18.lo⟩,
  ⟨highNodesPart19, Row0018Part19.lo⟩,
  ⟨highNodesPart20, Row0018Part20.lo⟩,
  ⟨highNodesPart21, Row0018Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x2d997e5cef6962f9d4ae9ab2bc20d8fc22664defbe9ade466e57017f3217c4870a8d6edbc3bdee21ce8d5dbdb529d8b02d5c1c7b322a75ec13e6d3a3c61e1dd570556f04e53c6dd15518c6fbe30e367d94d9f2a343bd9c2385cac69787e25df235779e4a8682c30e0cec4b1dde2f0c54dd121f570fb3a6330d12561f6bc5d32cc143338d3c3dbc9cb8ea4d43bd3f1dd1b793fc37840a9f9453316fd7be7f0b5b766b1b66cfc1406b155d8f570aa77a93b05936c76e769584d394d60448e8cd75caf88f22d699a29a09849c0d0b5bb96f89c57af2e7c306e1874a24c1deb187df812d769a4ad9a1fda643061d33d937076e85cf59bc9bf6172c28f804e44540416306f228edea8b9cd60365bcc49802d8ec0b25c87b43af2c3c4c14de07b58675d4d39a52a5a48f6dc1c319b3214cf7cca15fdde01d66ef32c75b89bac40dc63b1ca1dce4f162f7993a87e94d0c23bc83fc9e1ad507adf42b3801c15159f1c1af9331ff8fc33a8eb9c32cd303cbd7ba63d812bca3f4e43e11c9d09b012866068a56e4256697532d4f139ab9d173d6ffcfd8f6076eb9e7186b9b6589266b5ad7e092ac7c7885fa7cb08d74e6cbf05ed0753b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0018Part00.lo_sum,
    Row0018Part01.lo_sum,
    Row0018Part02.lo_sum,
    Row0018Part03.lo_sum,
    Row0018Part04.lo_sum,
    Row0018Part05.lo_sum,
    Row0018Part06.lo_sum,
    Row0018Part07.lo_sum,
    Row0018Part08.lo_sum,
    Row0018Part09.lo_sum,
    Row0018Part10.lo_sum,
    Row0018Part11.lo_sum,
    Row0018Part12.lo_sum,
    Row0018Part13.lo_sum,
    Row0018Part14.lo_sum,
    Row0018Part15.lo_sum,
    Row0018Part16.lo_sum,
    Row0018Part17.lo_sum,
    Row0018Part18.lo_sum,
    Row0018Part19.lo_sum,
    Row0018Part20.lo_sum,
    Row0018Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0018Part00.hi⟩,
  ⟨highNodesPart01, Row0018Part01.hi⟩,
  ⟨highNodesPart02, Row0018Part02.hi⟩,
  ⟨highNodesPart03, Row0018Part03.hi⟩,
  ⟨highNodesPart04, Row0018Part04.hi⟩,
  ⟨highNodesPart05, Row0018Part05.hi⟩,
  ⟨highNodesPart06, Row0018Part06.hi⟩,
  ⟨highNodesPart07, Row0018Part07.hi⟩,
  ⟨highNodesPart08, Row0018Part08.hi⟩,
  ⟨highNodesPart09, Row0018Part09.hi⟩,
  ⟨highNodesPart10, Row0018Part10.hi⟩,
  ⟨highNodesPart11, Row0018Part11.hi⟩,
  ⟨highNodesPart12, Row0018Part12.hi⟩,
  ⟨highNodesPart13, Row0018Part13.hi⟩,
  ⟨highNodesPart14, Row0018Part14.hi⟩,
  ⟨highNodesPart15, Row0018Part15.hi⟩,
  ⟨highNodesPart16, Row0018Part16.hi⟩,
  ⟨highNodesPart17, Row0018Part17.hi⟩,
  ⟨highNodesPart18, Row0018Part18.hi⟩,
  ⟨highNodesPart19, Row0018Part19.hi⟩,
  ⟨highNodesPart20, Row0018Part20.hi⟩,
  ⟨highNodesPart21, Row0018Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x2d997e5cef6962f9d4ae9ab2bc20d8fc22664defbe9ade466e57017f3217c4870a8d6edbc3bdee21ce8d5dbdb529d8b02d5c1c7b322a75ec13e6d3a3c61e1dd570556f04e53c6dd15518c6fbe30e367d94d9f2a343bd9c2385cac69787e25df235779e4a8682c30e0cec4b1dde2f0c54dd121f570fb3a6330d12561f6bc5d32cc143338d3c3dbc9cb8ea4d43bd3f1dd1b793fc37840a9f9453316fd7be7f0b5b766b1b66cfc1406b155d8f570aa77a93b05936c76e769584d394d60448e8cd75caf88f22d699a29a09849c0d0b5bb96f89c57af2e7c306e1874a24c1deb187df812d769a4ad9a1fda643061d33d937076e85cf59bc9bf6172c28f804e44540416306f228edea8b9cd60365bcc49802d8ec0b25c87b43af2c3c4c14de07b58675d4d39a52a5a48f6dc1c319b3214cf7cca15fdde01d66ef32c75b89bac40dc63b1ca1dce4f162f7993a87e94d0c23bc83fc9e1ad507adf42b3801c15159f1c1af9331ff8fc33a8eb9c32cd303cbd7ba63d812bca3f4e43e11c9d09b012866068a56e4256697532d4f139ab9d173d6ffcfd8f6076eb9e7186b9b6589266b5ad7e092ac7c7885fa7cb08d74e6cbf05ed07540 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0018Part00.hi_sum,
    Row0018Part01.hi_sum,
    Row0018Part02.hi_sum,
    Row0018Part03.hi_sum,
    Row0018Part04.hi_sum,
    Row0018Part05.hi_sum,
    Row0018Part06.hi_sum,
    Row0018Part07.hi_sum,
    Row0018Part08.hi_sum,
    Row0018Part09.hi_sum,
    Row0018Part10.hi_sum,
    Row0018Part11.hi_sum,
    Row0018Part12.hi_sum,
    Row0018Part13.hi_sum,
    Row0018Part14.hi_sum,
    Row0018Part15.hi_sum,
    Row0018Part16.hi_sum,
    Row0018Part17.hi_sum,
    Row0018Part18.hi_sum,
    Row0018Part19.hi_sum,
    Row0018Part20.hi_sum,
    Row0018Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (17 : Fin 1000) = true := by
  have hlo : (rowAt (17 : Fin 1000).val).lo = 0x2d997e5cef6962f9d4ae9ab2bc20d8fc22664defbe9ade466e57017f3217c4870a8d6edbc3bdee21ce8d5dbdb529d8b02d5c1c7b322a75ec13e6d3a3c61e1dd570556f04e53c6dd15518c6fbe30e367d94d9f2a343bd9c2385cac69787e25df235779e4a8682c30e0cec4b1dde2f0c54dd121f570fb3a6330d12561f6bc5d32cc143338d3c3dbc9cb8ea4d43bd3f1dd1b793fc37840a9f9453316fd7be7f0b5b766b1b66cfc1406b155d8f570aa77a93b05936c76e769584d394d60448e8cd75caf88f22d699a29a09849c0d0b5bb96f89c57af2e7c306e1874a24c1deb187df812d769a4ad9a1fda643061d33d937076e85cf59bc9bf6172c28f804e44540416306f228edea8b9cd60365bcc49802d8ec0b25c87b43af2c3c4c14de07b58675d4d39a52a5a48f6dc1c319b3214cf7cca15fdde01d66ef32c75b89bac40dc63b1ca1dce4f162f7993a87e94d0c23bc83fc9e1ad507adf42b3801c15159f1c1af9331ff8fc33a8eb9c32cd303cbd7ba63d812bca3f4e43e11c9d09b012866068a56e4256697532d4f139ab9d173d6ffcfd8f6076eb9e7186b9b6589266b5ad7e092ac7c7885fa7cb08d74e6cbf05ed0753b := by decide +kernel
  have hden : bracketDen (focusAt (17 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x2d997e5cef6962f9d4ae9ab2bc20d8fc22664defbe9ade466e57017f3217c4870a8d6edbc3bdee21ce8d5dbdb529d8b02d5c1c7b322a75ec13e6d3a3c61e1dd570556f04e53c6dd15518c6fbe30e367d94d9f2a343bd9c2385cac69787e25df235779e4a8682c30e0cec4b1dde2f0c54dd121f570fb3a6330d12561f6bc5d32cc143338d3c3dbc9cb8ea4d43bd3f1dd1b793fc37840a9f9453316fd7be7f0b5b766b1b66cfc1406b155d8f570aa77a93b05936c76e769584d394d60448e8cd75caf88f22d699a29a09849c0d0b5bb96f89c57af2e7c306e1874a24c1deb187df812d769a4ad9a1fda643061d33d937076e85cf59bc9bf6172c28f804e44540416306f228edea8b9cd60365bcc49802d8ec0b25c87b43af2c3c4c14de07b58675d4d39a52a5a48f6dc1c319b3214cf7cca15fdde01d66ef32c75b89bac40dc63b1ca1dce4f162f7993a87e94d0c23bc83fc9e1ad507adf42b3801c15159f1c1af9331ff8fc33a8eb9c32cd303cbd7ba63d812bca3f4e43e11c9d09b012866068a56e4256697532d4f139ab9d173d6ffcfd8f6076eb9e7186b9b6589266b5ad7e092ac7c7885fa7cb08d74e6cbf05ed0753b : ℤ) + 5 = 0x2d997e5cef6962f9d4ae9ab2bc20d8fc22664defbe9ade466e57017f3217c4870a8d6edbc3bdee21ce8d5dbdb529d8b02d5c1c7b322a75ec13e6d3a3c61e1dd570556f04e53c6dd15518c6fbe30e367d94d9f2a343bd9c2385cac69787e25df235779e4a8682c30e0cec4b1dde2f0c54dd121f570fb3a6330d12561f6bc5d32cc143338d3c3dbc9cb8ea4d43bd3f1dd1b793fc37840a9f9453316fd7be7f0b5b766b1b66cfc1406b155d8f570aa77a93b05936c76e769584d394d60448e8cd75caf88f22d699a29a09849c0d0b5bb96f89c57af2e7c306e1874a24c1deb187df812d769a4ad9a1fda643061d33d937076e85cf59bc9bf6172c28f804e44540416306f228edea8b9cd60365bcc49802d8ec0b25c87b43af2c3c4c14de07b58675d4d39a52a5a48f6dc1c319b3214cf7cca15fdde01d66ef32c75b89bac40dc63b1ca1dce4f162f7993a87e94d0c23bc83fc9e1ad507adf42b3801c15159f1c1af9331ff8fc33a8eb9c32cd303cbd7ba63d812bca3f4e43e11c9d09b012866068a56e4256697532d4f139ab9d173d6ffcfd8f6076eb9e7186b9b6589266b5ad7e092ac7c7885fa7cb08d74e6cbf05ed07540 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0018 :
    betaHardy (catalogLo (17 : Fin 1000)) * betaHardy (catalogHi (17 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
