import Fujii.HardyHigh.Row0006Part00
import Fujii.HardyHigh.Row0006Part01
import Fujii.HardyHigh.Row0006Part02
import Fujii.HardyHigh.Row0006Part03
import Fujii.HardyHigh.Row0006Part04
import Fujii.HardyHigh.Row0006Part05
import Fujii.HardyHigh.Row0006Part06
import Fujii.HardyHigh.Row0006Part07
import Fujii.HardyHigh.Row0006Part08
import Fujii.HardyHigh.Row0006Part09
import Fujii.HardyHigh.Row0006Part10
import Fujii.HardyHigh.Row0006Part11
import Fujii.HardyHigh.Row0006Part12
import Fujii.HardyHigh.Row0006Part13
import Fujii.HardyHigh.Row0006Part14
import Fujii.HardyHigh.Row0006Part15
import Fujii.HardyHigh.Row0006Part16
import Fujii.HardyHigh.Row0006Part17
import Fujii.HardyHigh.Row0006Part18
import Fujii.HardyHigh.Row0006Part19
import Fujii.HardyHigh.Row0006Part20
import Fujii.HardyHigh.Row0006Part21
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
  ⟨highNodesPart00, Row0006Part00.lo⟩,
  ⟨highNodesPart01, Row0006Part01.lo⟩,
  ⟨highNodesPart02, Row0006Part02.lo⟩,
  ⟨highNodesPart03, Row0006Part03.lo⟩,
  ⟨highNodesPart04, Row0006Part04.lo⟩,
  ⟨highNodesPart05, Row0006Part05.lo⟩,
  ⟨highNodesPart06, Row0006Part06.lo⟩,
  ⟨highNodesPart07, Row0006Part07.lo⟩,
  ⟨highNodesPart08, Row0006Part08.lo⟩,
  ⟨highNodesPart09, Row0006Part09.lo⟩,
  ⟨highNodesPart10, Row0006Part10.lo⟩,
  ⟨highNodesPart11, Row0006Part11.lo⟩,
  ⟨highNodesPart12, Row0006Part12.lo⟩,
  ⟨highNodesPart13, Row0006Part13.lo⟩,
  ⟨highNodesPart14, Row0006Part14.lo⟩,
  ⟨highNodesPart15, Row0006Part15.lo⟩,
  ⟨highNodesPart16, Row0006Part16.lo⟩,
  ⟨highNodesPart17, Row0006Part17.lo⟩,
  ⟨highNodesPart18, Row0006Part18.lo⟩,
  ⟨highNodesPart19, Row0006Part19.lo⟩,
  ⟨highNodesPart20, Row0006Part20.lo⟩,
  ⟨highNodesPart21, Row0006Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x15735b43d99d95f1701526d8d3b18b9d747bcc1430b516466c69c96b8510a0c2be75a1a100b3a7e754facd9f1eb4a247d5ac9f14e2003808dd8e91f886e392c23fa0414c130ec289d4ff04cff53c36a64af0544276e9e9037dc6ab38face1729cd86f4ffec51ae879389326b79a0428e2e5663630aff32b2777d0d371528d9fca346043d0e7dbd09e1f3742ec927a052e53be165bd01c0f7787018fd3df1b98f0159b358c69684edbe8b74534e584cada55815eeeb369c0f6aeae14d176fabdda473cb5f5634340e2ca5d2dee582b2fdeea1625d6d968bf40da20565d81629fe235af300af21f0a5b6bd12d9f8c6b398bfab007e511f0e9374fc7b0d2d29888796681cc148e9857d0c8a98092c01ad2ad8c6ffb9574ceec99d8692beef4c7ae615694f9a725f145924b5b22c19020ff754aa2a9aa909fe38efdea6b8ed8293f6b91261972a18737042fa24900eef3d099b170716fd9939c06437016f1c87acfc121f78fb798d131902a317e00b324ca903200ca7a45a44ef208af1d6991a55454245dc4bba4a85c476781f5b2ed5a30958d2576580848a7a7cd6f0392b28d88e8a610d5ac4e891b417a5383ee26f680e1d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0006Part00.lo_sum,
    Row0006Part01.lo_sum,
    Row0006Part02.lo_sum,
    Row0006Part03.lo_sum,
    Row0006Part04.lo_sum,
    Row0006Part05.lo_sum,
    Row0006Part06.lo_sum,
    Row0006Part07.lo_sum,
    Row0006Part08.lo_sum,
    Row0006Part09.lo_sum,
    Row0006Part10.lo_sum,
    Row0006Part11.lo_sum,
    Row0006Part12.lo_sum,
    Row0006Part13.lo_sum,
    Row0006Part14.lo_sum,
    Row0006Part15.lo_sum,
    Row0006Part16.lo_sum,
    Row0006Part17.lo_sum,
    Row0006Part18.lo_sum,
    Row0006Part19.lo_sum,
    Row0006Part20.lo_sum,
    Row0006Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0006Part00.hi⟩,
  ⟨highNodesPart01, Row0006Part01.hi⟩,
  ⟨highNodesPart02, Row0006Part02.hi⟩,
  ⟨highNodesPart03, Row0006Part03.hi⟩,
  ⟨highNodesPart04, Row0006Part04.hi⟩,
  ⟨highNodesPart05, Row0006Part05.hi⟩,
  ⟨highNodesPart06, Row0006Part06.hi⟩,
  ⟨highNodesPart07, Row0006Part07.hi⟩,
  ⟨highNodesPart08, Row0006Part08.hi⟩,
  ⟨highNodesPart09, Row0006Part09.hi⟩,
  ⟨highNodesPart10, Row0006Part10.hi⟩,
  ⟨highNodesPart11, Row0006Part11.hi⟩,
  ⟨highNodesPart12, Row0006Part12.hi⟩,
  ⟨highNodesPart13, Row0006Part13.hi⟩,
  ⟨highNodesPart14, Row0006Part14.hi⟩,
  ⟨highNodesPart15, Row0006Part15.hi⟩,
  ⟨highNodesPart16, Row0006Part16.hi⟩,
  ⟨highNodesPart17, Row0006Part17.hi⟩,
  ⟨highNodesPart18, Row0006Part18.hi⟩,
  ⟨highNodesPart19, Row0006Part19.hi⟩,
  ⟨highNodesPart20, Row0006Part20.hi⟩,
  ⟨highNodesPart21, Row0006Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x15735b43d99d95f1701526d8d3b18b9d747bcc1430b516466c69c96b8510a0c2be75a1a100b3a7e754facd9f1eb4a247d5ac9f14e2003808dd8e91f886e392c23fa0414c130ec289d4ff04cff53c36a64af0544276e9e9037dc6ab38face1729cd86f4ffec51ae879389326b79a0428e2e5663630aff32b2777d0d371528d9fca346043d0e7dbd09e1f3742ec927a052e53be165bd01c0f7787018fd3df1b98f0159b358c69684edbe8b74534e584cada55815eeeb369c0f6aeae14d176fabdda473cb5f5634340e2ca5d2dee582b2fdeea1625d6d968bf40da20565d81629fe235af300af21f0a5b6bd12d9f8c6b398bfab007e511f0e9374fc7b0d2d29888796681cc148e9857d0c8a98092c01ad2ad8c6ffb9574ceec99d8692beef4c7ae615694f9a725f145924b5b22c19020ff754aa2a9aa909fe38efdea6b8ed8293f6b91261972a18737042fa24900eef3d099b170716fd9939c06437016f1c87acfc121f78fb798d131902a317e00b324ca903200ca7a45a44ef208af1d6991a55454245dc4bba4a85c476781f5b2ed5a30958d2576580848a7a7cd6f0392b28d88e8a610d5ac4e891b417a5383ee26f680e22 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0006Part00.hi_sum,
    Row0006Part01.hi_sum,
    Row0006Part02.hi_sum,
    Row0006Part03.hi_sum,
    Row0006Part04.hi_sum,
    Row0006Part05.hi_sum,
    Row0006Part06.hi_sum,
    Row0006Part07.hi_sum,
    Row0006Part08.hi_sum,
    Row0006Part09.hi_sum,
    Row0006Part10.hi_sum,
    Row0006Part11.hi_sum,
    Row0006Part12.hi_sum,
    Row0006Part13.hi_sum,
    Row0006Part14.hi_sum,
    Row0006Part15.hi_sum,
    Row0006Part16.hi_sum,
    Row0006Part17.hi_sum,
    Row0006Part18.hi_sum,
    Row0006Part19.hi_sum,
    Row0006Part20.hi_sum,
    Row0006Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (5 : Fin 1000) = true := by
  have hlo : (rowAt (5 : Fin 1000).val).lo = 0x15735b43d99d95f1701526d8d3b18b9d747bcc1430b516466c69c96b8510a0c2be75a1a100b3a7e754facd9f1eb4a247d5ac9f14e2003808dd8e91f886e392c23fa0414c130ec289d4ff04cff53c36a64af0544276e9e9037dc6ab38face1729cd86f4ffec51ae879389326b79a0428e2e5663630aff32b2777d0d371528d9fca346043d0e7dbd09e1f3742ec927a052e53be165bd01c0f7787018fd3df1b98f0159b358c69684edbe8b74534e584cada55815eeeb369c0f6aeae14d176fabdda473cb5f5634340e2ca5d2dee582b2fdeea1625d6d968bf40da20565d81629fe235af300af21f0a5b6bd12d9f8c6b398bfab007e511f0e9374fc7b0d2d29888796681cc148e9857d0c8a98092c01ad2ad8c6ffb9574ceec99d8692beef4c7ae615694f9a725f145924b5b22c19020ff754aa2a9aa909fe38efdea6b8ed8293f6b91261972a18737042fa24900eef3d099b170716fd9939c06437016f1c87acfc121f78fb798d131902a317e00b324ca903200ca7a45a44ef208af1d6991a55454245dc4bba4a85c476781f5b2ed5a30958d2576580848a7a7cd6f0392b28d88e8a610d5ac4e891b417a5383ee26f680e1d := by decide +kernel
  have hden : bracketDen (focusAt (5 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x15735b43d99d95f1701526d8d3b18b9d747bcc1430b516466c69c96b8510a0c2be75a1a100b3a7e754facd9f1eb4a247d5ac9f14e2003808dd8e91f886e392c23fa0414c130ec289d4ff04cff53c36a64af0544276e9e9037dc6ab38face1729cd86f4ffec51ae879389326b79a0428e2e5663630aff32b2777d0d371528d9fca346043d0e7dbd09e1f3742ec927a052e53be165bd01c0f7787018fd3df1b98f0159b358c69684edbe8b74534e584cada55815eeeb369c0f6aeae14d176fabdda473cb5f5634340e2ca5d2dee582b2fdeea1625d6d968bf40da20565d81629fe235af300af21f0a5b6bd12d9f8c6b398bfab007e511f0e9374fc7b0d2d29888796681cc148e9857d0c8a98092c01ad2ad8c6ffb9574ceec99d8692beef4c7ae615694f9a725f145924b5b22c19020ff754aa2a9aa909fe38efdea6b8ed8293f6b91261972a18737042fa24900eef3d099b170716fd9939c06437016f1c87acfc121f78fb798d131902a317e00b324ca903200ca7a45a44ef208af1d6991a55454245dc4bba4a85c476781f5b2ed5a30958d2576580848a7a7cd6f0392b28d88e8a610d5ac4e891b417a5383ee26f680e1d : ℤ) + 5 = 0x15735b43d99d95f1701526d8d3b18b9d747bcc1430b516466c69c96b8510a0c2be75a1a100b3a7e754facd9f1eb4a247d5ac9f14e2003808dd8e91f886e392c23fa0414c130ec289d4ff04cff53c36a64af0544276e9e9037dc6ab38face1729cd86f4ffec51ae879389326b79a0428e2e5663630aff32b2777d0d371528d9fca346043d0e7dbd09e1f3742ec927a052e53be165bd01c0f7787018fd3df1b98f0159b358c69684edbe8b74534e584cada55815eeeb369c0f6aeae14d176fabdda473cb5f5634340e2ca5d2dee582b2fdeea1625d6d968bf40da20565d81629fe235af300af21f0a5b6bd12d9f8c6b398bfab007e511f0e9374fc7b0d2d29888796681cc148e9857d0c8a98092c01ad2ad8c6ffb9574ceec99d8692beef4c7ae615694f9a725f145924b5b22c19020ff754aa2a9aa909fe38efdea6b8ed8293f6b91261972a18737042fa24900eef3d099b170716fd9939c06437016f1c87acfc121f78fb798d131902a317e00b324ca903200ca7a45a44ef208af1d6991a55454245dc4bba4a85c476781f5b2ed5a30958d2576580848a7a7cd6f0392b28d88e8a610d5ac4e891b417a5383ee26f680e22 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0006 :
    betaHardy (catalogLo (5 : Fin 1000)) * betaHardy (catalogHi (5 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
