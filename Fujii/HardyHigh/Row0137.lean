import Fujii.HardyHigh.Row0137Part00
import Fujii.HardyHigh.Row0137Part01
import Fujii.HardyHigh.Row0137Part02
import Fujii.HardyHigh.Row0137Part03
import Fujii.HardyHigh.Row0137Part04
import Fujii.HardyHigh.Row0137Part05
import Fujii.HardyHigh.Row0137Part06
import Fujii.HardyHigh.Row0137Part07
import Fujii.HardyHigh.Row0137Part08
import Fujii.HardyHigh.Row0137Part09
import Fujii.HardyHigh.Row0137Part10
import Fujii.HardyHigh.Row0137Part11
import Fujii.HardyHigh.Row0137Part12
import Fujii.HardyHigh.Row0137Part13
import Fujii.HardyHigh.Row0137Part14
import Fujii.HardyHigh.Row0137Part15
import Fujii.HardyHigh.Row0137Part16
import Fujii.HardyHigh.Row0137Part17
import Fujii.HardyHigh.Row0137Part18
import Fujii.HardyHigh.Row0137Part19
import Fujii.HardyHigh.Row0137Part20
import Fujii.HardyHigh.Row0137Part21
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
  ⟨highNodesPart00, Row0137Part00.lo⟩,
  ⟨highNodesPart01, Row0137Part01.lo⟩,
  ⟨highNodesPart02, Row0137Part02.lo⟩,
  ⟨highNodesPart03, Row0137Part03.lo⟩,
  ⟨highNodesPart04, Row0137Part04.lo⟩,
  ⟨highNodesPart05, Row0137Part05.lo⟩,
  ⟨highNodesPart06, Row0137Part06.lo⟩,
  ⟨highNodesPart07, Row0137Part07.lo⟩,
  ⟨highNodesPart08, Row0137Part08.lo⟩,
  ⟨highNodesPart09, Row0137Part09.lo⟩,
  ⟨highNodesPart10, Row0137Part10.lo⟩,
  ⟨highNodesPart11, Row0137Part11.lo⟩,
  ⟨highNodesPart12, Row0137Part12.lo⟩,
  ⟨highNodesPart13, Row0137Part13.lo⟩,
  ⟨highNodesPart14, Row0137Part14.lo⟩,
  ⟨highNodesPart15, Row0137Part15.lo⟩,
  ⟨highNodesPart16, Row0137Part16.lo⟩,
  ⟨highNodesPart17, Row0137Part17.lo⟩,
  ⟨highNodesPart18, Row0137Part18.lo⟩,
  ⟨highNodesPart19, Row0137Part19.lo⟩,
  ⟨highNodesPart20, Row0137Part20.lo⟩,
  ⟨highNodesPart21, Row0137Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd994f97518fcf9e20e713a764a53c99b7049ea8728374daf78d09f40f0025e1a7245dc8bf821081ba6a9ca845ff836e0dffc3ba5777d46bb96380632d62c66548d4e95452425c0c88c576a646885562abd382abda1cf7985c643e4cf5651dd258532a9ca6559ee54b2c936a10dbdbe18f6b777cb7cbcafdc225920596f79b96a2e3da06cf3f1f3c799dcee56efbbd3359ecccd24ee0ac76380f816806fe4c56bdf8232b03502d7232abc81a8f39fd9491a13d4c61042883ad07aa88c68a6242bca8b7f652e5663e968ee74e8fda8eb07c8f709b8e432816dceb7a2bc1810af450abc7cbffca253a0f1c6c273ba58fdc57c2355c7c8204f49954255e04c3350cb919f60a0fccb5c223598a0509a8f666b77b13a70638b1f358258bf4e2a6f40b58ce92d50c0387b3b96d133d3df767ad6c755345c8b1e92ce8c28c27a7ed8130a71a9e386a0fed1bc07317d38522a6380432ba069b5e13c8215d83674857483be14361cb43b261ee51ba35a17460a973570dfbd6aee7e513e70a7054e6e178a140f1a6100a2f8d9d309c2c87e020bb572580d05c29dc55c755f50ae8139caf984faf914d6891ecf69a26dba47579ac59d24 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0137Part00.lo_sum,
    Row0137Part01.lo_sum,
    Row0137Part02.lo_sum,
    Row0137Part03.lo_sum,
    Row0137Part04.lo_sum,
    Row0137Part05.lo_sum,
    Row0137Part06.lo_sum,
    Row0137Part07.lo_sum,
    Row0137Part08.lo_sum,
    Row0137Part09.lo_sum,
    Row0137Part10.lo_sum,
    Row0137Part11.lo_sum,
    Row0137Part12.lo_sum,
    Row0137Part13.lo_sum,
    Row0137Part14.lo_sum,
    Row0137Part15.lo_sum,
    Row0137Part16.lo_sum,
    Row0137Part17.lo_sum,
    Row0137Part18.lo_sum,
    Row0137Part19.lo_sum,
    Row0137Part20.lo_sum,
    Row0137Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0137Part00.hi⟩,
  ⟨highNodesPart01, Row0137Part01.hi⟩,
  ⟨highNodesPart02, Row0137Part02.hi⟩,
  ⟨highNodesPart03, Row0137Part03.hi⟩,
  ⟨highNodesPart04, Row0137Part04.hi⟩,
  ⟨highNodesPart05, Row0137Part05.hi⟩,
  ⟨highNodesPart06, Row0137Part06.hi⟩,
  ⟨highNodesPart07, Row0137Part07.hi⟩,
  ⟨highNodesPart08, Row0137Part08.hi⟩,
  ⟨highNodesPart09, Row0137Part09.hi⟩,
  ⟨highNodesPart10, Row0137Part10.hi⟩,
  ⟨highNodesPart11, Row0137Part11.hi⟩,
  ⟨highNodesPart12, Row0137Part12.hi⟩,
  ⟨highNodesPart13, Row0137Part13.hi⟩,
  ⟨highNodesPart14, Row0137Part14.hi⟩,
  ⟨highNodesPart15, Row0137Part15.hi⟩,
  ⟨highNodesPart16, Row0137Part16.hi⟩,
  ⟨highNodesPart17, Row0137Part17.hi⟩,
  ⟨highNodesPart18, Row0137Part18.hi⟩,
  ⟨highNodesPart19, Row0137Part19.hi⟩,
  ⟨highNodesPart20, Row0137Part20.hi⟩,
  ⟨highNodesPart21, Row0137Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd994f97518fcf9e20e713a764a53c99b7049ea8728374daf78d09f40f0025e1a7245dc8bf821081ba6a9ca845ff836e0dffc3ba5777d46bb96380632d62c66548d4e95452425c0c88c576a646885562abd382abda1cf7985c643e4cf5651dd258532a9ca6559ee54b2c936a10dbdbe18f6b777cb7cbcafdc225920596f79b96a2e3da06cf3f1f3c799dcee56efbbd3359ecccd24ee0ac76380f816806fe4c56bdf8232b03502d7232abc81a8f39fd9491a13d4c61042883ad07aa88c68a6242bca8b7f652e5663e968ee74e8fda8eb07c8f709b8e432816dceb7a2bc1810af450abc7cbffca253a0f1c6c273ba58fdc57c2355c7c8204f49954255e04c3350cb919f60a0fccb5c223598a0509a8f666b77b13a70638b1f358258bf4e2a6f40b58ce92d50c0387b3b96d133d3df767ad6c755345c8b1e92ce8c28c27a7ed8130a71a9e386a0fed1bc07317d38522a6380432ba069b5e13c8215d83674857483be14361cb43b261ee51ba35a17460a973570dfbd6aee7e513e70a7054e6e178a140f1a6100a2f8d9d309c2c87e020bb572580d05c29dc55c755f50ae8139caf984faf914d6891ecf69a26dba47579ac59d29 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0137Part00.hi_sum,
    Row0137Part01.hi_sum,
    Row0137Part02.hi_sum,
    Row0137Part03.hi_sum,
    Row0137Part04.hi_sum,
    Row0137Part05.hi_sum,
    Row0137Part06.hi_sum,
    Row0137Part07.hi_sum,
    Row0137Part08.hi_sum,
    Row0137Part09.hi_sum,
    Row0137Part10.hi_sum,
    Row0137Part11.hi_sum,
    Row0137Part12.hi_sum,
    Row0137Part13.hi_sum,
    Row0137Part14.hi_sum,
    Row0137Part15.hi_sum,
    Row0137Part16.hi_sum,
    Row0137Part17.hi_sum,
    Row0137Part18.hi_sum,
    Row0137Part19.hi_sum,
    Row0137Part20.hi_sum,
    Row0137Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (136 : Fin 1000) = true := by
  have hlo : (rowAt (136 : Fin 1000).val).lo = 0xd994f97518fcf9e20e713a764a53c99b7049ea8728374daf78d09f40f0025e1a7245dc8bf821081ba6a9ca845ff836e0dffc3ba5777d46bb96380632d62c66548d4e95452425c0c88c576a646885562abd382abda1cf7985c643e4cf5651dd258532a9ca6559ee54b2c936a10dbdbe18f6b777cb7cbcafdc225920596f79b96a2e3da06cf3f1f3c799dcee56efbbd3359ecccd24ee0ac76380f816806fe4c56bdf8232b03502d7232abc81a8f39fd9491a13d4c61042883ad07aa88c68a6242bca8b7f652e5663e968ee74e8fda8eb07c8f709b8e432816dceb7a2bc1810af450abc7cbffca253a0f1c6c273ba58fdc57c2355c7c8204f49954255e04c3350cb919f60a0fccb5c223598a0509a8f666b77b13a70638b1f358258bf4e2a6f40b58ce92d50c0387b3b96d133d3df767ad6c755345c8b1e92ce8c28c27a7ed8130a71a9e386a0fed1bc07317d38522a6380432ba069b5e13c8215d83674857483be14361cb43b261ee51ba35a17460a973570dfbd6aee7e513e70a7054e6e178a140f1a6100a2f8d9d309c2c87e020bb572580d05c29dc55c755f50ae8139caf984faf914d6891ecf69a26dba47579ac59d24 := by decide +kernel
  have hden : bracketDen (focusAt (136 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd994f97518fcf9e20e713a764a53c99b7049ea8728374daf78d09f40f0025e1a7245dc8bf821081ba6a9ca845ff836e0dffc3ba5777d46bb96380632d62c66548d4e95452425c0c88c576a646885562abd382abda1cf7985c643e4cf5651dd258532a9ca6559ee54b2c936a10dbdbe18f6b777cb7cbcafdc225920596f79b96a2e3da06cf3f1f3c799dcee56efbbd3359ecccd24ee0ac76380f816806fe4c56bdf8232b03502d7232abc81a8f39fd9491a13d4c61042883ad07aa88c68a6242bca8b7f652e5663e968ee74e8fda8eb07c8f709b8e432816dceb7a2bc1810af450abc7cbffca253a0f1c6c273ba58fdc57c2355c7c8204f49954255e04c3350cb919f60a0fccb5c223598a0509a8f666b77b13a70638b1f358258bf4e2a6f40b58ce92d50c0387b3b96d133d3df767ad6c755345c8b1e92ce8c28c27a7ed8130a71a9e386a0fed1bc07317d38522a6380432ba069b5e13c8215d83674857483be14361cb43b261ee51ba35a17460a973570dfbd6aee7e513e70a7054e6e178a140f1a6100a2f8d9d309c2c87e020bb572580d05c29dc55c755f50ae8139caf984faf914d6891ecf69a26dba47579ac59d24 : ℤ) + 5 = 0xd994f97518fcf9e20e713a764a53c99b7049ea8728374daf78d09f40f0025e1a7245dc8bf821081ba6a9ca845ff836e0dffc3ba5777d46bb96380632d62c66548d4e95452425c0c88c576a646885562abd382abda1cf7985c643e4cf5651dd258532a9ca6559ee54b2c936a10dbdbe18f6b777cb7cbcafdc225920596f79b96a2e3da06cf3f1f3c799dcee56efbbd3359ecccd24ee0ac76380f816806fe4c56bdf8232b03502d7232abc81a8f39fd9491a13d4c61042883ad07aa88c68a6242bca8b7f652e5663e968ee74e8fda8eb07c8f709b8e432816dceb7a2bc1810af450abc7cbffca253a0f1c6c273ba58fdc57c2355c7c8204f49954255e04c3350cb919f60a0fccb5c223598a0509a8f666b77b13a70638b1f358258bf4e2a6f40b58ce92d50c0387b3b96d133d3df767ad6c755345c8b1e92ce8c28c27a7ed8130a71a9e386a0fed1bc07317d38522a6380432ba069b5e13c8215d83674857483be14361cb43b261ee51ba35a17460a973570dfbd6aee7e513e70a7054e6e178a140f1a6100a2f8d9d309c2c87e020bb572580d05c29dc55c755f50ae8139caf984faf914d6891ecf69a26dba47579ac59d29 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0137 :
    betaHardy (catalogLo (136 : Fin 1000)) * betaHardy (catalogHi (136 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
