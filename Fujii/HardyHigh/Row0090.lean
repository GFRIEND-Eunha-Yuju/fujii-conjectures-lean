import Fujii.HardyHigh.Row0090Part00
import Fujii.HardyHigh.Row0090Part01
import Fujii.HardyHigh.Row0090Part02
import Fujii.HardyHigh.Row0090Part03
import Fujii.HardyHigh.Row0090Part04
import Fujii.HardyHigh.Row0090Part05
import Fujii.HardyHigh.Row0090Part06
import Fujii.HardyHigh.Row0090Part07
import Fujii.HardyHigh.Row0090Part08
import Fujii.HardyHigh.Row0090Part09
import Fujii.HardyHigh.Row0090Part10
import Fujii.HardyHigh.Row0090Part11
import Fujii.HardyHigh.Row0090Part12
import Fujii.HardyHigh.Row0090Part13
import Fujii.HardyHigh.Row0090Part14
import Fujii.HardyHigh.Row0090Part15
import Fujii.HardyHigh.Row0090Part16
import Fujii.HardyHigh.Row0090Part17
import Fujii.HardyHigh.Row0090Part18
import Fujii.HardyHigh.Row0090Part19
import Fujii.HardyHigh.Row0090Part20
import Fujii.HardyHigh.Row0090Part21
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
  ⟨highNodesPart00, Row0090Part00.lo⟩,
  ⟨highNodesPart01, Row0090Part01.lo⟩,
  ⟨highNodesPart02, Row0090Part02.lo⟩,
  ⟨highNodesPart03, Row0090Part03.lo⟩,
  ⟨highNodesPart04, Row0090Part04.lo⟩,
  ⟨highNodesPart05, Row0090Part05.lo⟩,
  ⟨highNodesPart06, Row0090Part06.lo⟩,
  ⟨highNodesPart07, Row0090Part07.lo⟩,
  ⟨highNodesPart08, Row0090Part08.lo⟩,
  ⟨highNodesPart09, Row0090Part09.lo⟩,
  ⟨highNodesPart10, Row0090Part10.lo⟩,
  ⟨highNodesPart11, Row0090Part11.lo⟩,
  ⟨highNodesPart12, Row0090Part12.lo⟩,
  ⟨highNodesPart13, Row0090Part13.lo⟩,
  ⟨highNodesPart14, Row0090Part14.lo⟩,
  ⟨highNodesPart15, Row0090Part15.lo⟩,
  ⟨highNodesPart16, Row0090Part16.lo⟩,
  ⟨highNodesPart17, Row0090Part17.lo⟩,
  ⟨highNodesPart18, Row0090Part18.lo⟩,
  ⟨highNodesPart19, Row0090Part19.lo⟩,
  ⟨highNodesPart20, Row0090Part20.lo⟩,
  ⟨highNodesPart21, Row0090Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x9ba676b246e5f54ea21e5c3c08f1b235d52c4448358d2cd20c6c9f3b51bfee8727c52a517daff7cffe0699b3ed3b890e811c6daf923f1422e0dcb56dcb25188f69221641376cd4229951ae2c05b9f9c67fce1bd30f37633b9c808bb7dee577c91226d27fde285aa8fe92d11c40169a55acdd849a95260f43ec819e168da926454cf2d13fd22b1d8c5d0f932fae9da454b8a0b7562830bee4e57b9432a0be1f9f2d8db4a999b78d59eba7d47be68819526762ef407d75989b4f47b29779abab58aeaeafd97405bf6140ffd7f1dd6a9875365a979efe3a38826329e53fe9feed2cabf695be96463412911c1cad679b6d0acc935202919ed91e3515386ff6ad3acecf4eae177c7b75baff459df5e0e36d3c2b0b0f82862aab65e1583b687bc55679001302897de6243345b7efa511d4b30d6651c31496eb2be77708d01f3e2e7b3e0b812c40e24ec7ca2287e733a2f79cb35237ced253a21ffe3e4e2c3b6de3ca0c0d0b82b95a92fc5c27d9e0124d7cbd34d745c4bae88bfd1be9b9bb33d6d8e907ea062323d726f1440006a68dab59a33226787f146dc57ef42f47c6cfe8e6d30939ea2c682021775ba644c2ea6ec59c532d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0090Part00.lo_sum,
    Row0090Part01.lo_sum,
    Row0090Part02.lo_sum,
    Row0090Part03.lo_sum,
    Row0090Part04.lo_sum,
    Row0090Part05.lo_sum,
    Row0090Part06.lo_sum,
    Row0090Part07.lo_sum,
    Row0090Part08.lo_sum,
    Row0090Part09.lo_sum,
    Row0090Part10.lo_sum,
    Row0090Part11.lo_sum,
    Row0090Part12.lo_sum,
    Row0090Part13.lo_sum,
    Row0090Part14.lo_sum,
    Row0090Part15.lo_sum,
    Row0090Part16.lo_sum,
    Row0090Part17.lo_sum,
    Row0090Part18.lo_sum,
    Row0090Part19.lo_sum,
    Row0090Part20.lo_sum,
    Row0090Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0090Part00.hi⟩,
  ⟨highNodesPart01, Row0090Part01.hi⟩,
  ⟨highNodesPart02, Row0090Part02.hi⟩,
  ⟨highNodesPart03, Row0090Part03.hi⟩,
  ⟨highNodesPart04, Row0090Part04.hi⟩,
  ⟨highNodesPart05, Row0090Part05.hi⟩,
  ⟨highNodesPart06, Row0090Part06.hi⟩,
  ⟨highNodesPart07, Row0090Part07.hi⟩,
  ⟨highNodesPart08, Row0090Part08.hi⟩,
  ⟨highNodesPart09, Row0090Part09.hi⟩,
  ⟨highNodesPart10, Row0090Part10.hi⟩,
  ⟨highNodesPart11, Row0090Part11.hi⟩,
  ⟨highNodesPart12, Row0090Part12.hi⟩,
  ⟨highNodesPart13, Row0090Part13.hi⟩,
  ⟨highNodesPart14, Row0090Part14.hi⟩,
  ⟨highNodesPart15, Row0090Part15.hi⟩,
  ⟨highNodesPart16, Row0090Part16.hi⟩,
  ⟨highNodesPart17, Row0090Part17.hi⟩,
  ⟨highNodesPart18, Row0090Part18.hi⟩,
  ⟨highNodesPart19, Row0090Part19.hi⟩,
  ⟨highNodesPart20, Row0090Part20.hi⟩,
  ⟨highNodesPart21, Row0090Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x9ba676b246e5f54ea21e5c3c08f1b235d52c4448358d2cd20c6c9f3b51bfee8727c52a517daff7cffe0699b3ed3b890e811c6daf923f1422e0dcb56dcb25188f69221641376cd4229951ae2c05b9f9c67fce1bd30f37633b9c808bb7dee577c91226d27fde285aa8fe92d11c40169a55acdd849a95260f43ec819e168da926454cf2d13fd22b1d8c5d0f932fae9da454b8a0b7562830bee4e57b9432a0be1f9f2d8db4a999b78d59eba7d47be68819526762ef407d75989b4f47b29779abab58aeaeafd97405bf6140ffd7f1dd6a9875365a979efe3a38826329e53fe9feed2cabf695be96463412911c1cad679b6d0acc935202919ed91e3515386ff6ad3acecf4eae177c7b75baff459df5e0e36d3c2b0b0f82862aab65e1583b687bc55679001302897de6243345b7efa511d4b30d6651c31496eb2be77708d01f3e2e7b3e0b812c40e24ec7ca2287e733a2f79cb35237ced253a21ffe3e4e2c3b6de3ca0c0d0b82b95a92fc5c27d9e0124d7cbd34d745c4bae88bfd1be9b9bb33d6d8e907ea062323d726f1440006a68dab59a33226787f146dc57ef42f47c6cfe8e6d30939ea2c682021775ba644c2ea6ec59c5332 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0090Part00.hi_sum,
    Row0090Part01.hi_sum,
    Row0090Part02.hi_sum,
    Row0090Part03.hi_sum,
    Row0090Part04.hi_sum,
    Row0090Part05.hi_sum,
    Row0090Part06.hi_sum,
    Row0090Part07.hi_sum,
    Row0090Part08.hi_sum,
    Row0090Part09.hi_sum,
    Row0090Part10.hi_sum,
    Row0090Part11.hi_sum,
    Row0090Part12.hi_sum,
    Row0090Part13.hi_sum,
    Row0090Part14.hi_sum,
    Row0090Part15.hi_sum,
    Row0090Part16.hi_sum,
    Row0090Part17.hi_sum,
    Row0090Part18.hi_sum,
    Row0090Part19.hi_sum,
    Row0090Part20.hi_sum,
    Row0090Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (89 : Fin 1000) = true := by
  have hlo : (rowAt (89 : Fin 1000).val).lo = 0x9ba676b246e5f54ea21e5c3c08f1b235d52c4448358d2cd20c6c9f3b51bfee8727c52a517daff7cffe0699b3ed3b890e811c6daf923f1422e0dcb56dcb25188f69221641376cd4229951ae2c05b9f9c67fce1bd30f37633b9c808bb7dee577c91226d27fde285aa8fe92d11c40169a55acdd849a95260f43ec819e168da926454cf2d13fd22b1d8c5d0f932fae9da454b8a0b7562830bee4e57b9432a0be1f9f2d8db4a999b78d59eba7d47be68819526762ef407d75989b4f47b29779abab58aeaeafd97405bf6140ffd7f1dd6a9875365a979efe3a38826329e53fe9feed2cabf695be96463412911c1cad679b6d0acc935202919ed91e3515386ff6ad3acecf4eae177c7b75baff459df5e0e36d3c2b0b0f82862aab65e1583b687bc55679001302897de6243345b7efa511d4b30d6651c31496eb2be77708d01f3e2e7b3e0b812c40e24ec7ca2287e733a2f79cb35237ced253a21ffe3e4e2c3b6de3ca0c0d0b82b95a92fc5c27d9e0124d7cbd34d745c4bae88bfd1be9b9bb33d6d8e907ea062323d726f1440006a68dab59a33226787f146dc57ef42f47c6cfe8e6d30939ea2c682021775ba644c2ea6ec59c532d := by decide +kernel
  have hden : bracketDen (focusAt (89 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x9ba676b246e5f54ea21e5c3c08f1b235d52c4448358d2cd20c6c9f3b51bfee8727c52a517daff7cffe0699b3ed3b890e811c6daf923f1422e0dcb56dcb25188f69221641376cd4229951ae2c05b9f9c67fce1bd30f37633b9c808bb7dee577c91226d27fde285aa8fe92d11c40169a55acdd849a95260f43ec819e168da926454cf2d13fd22b1d8c5d0f932fae9da454b8a0b7562830bee4e57b9432a0be1f9f2d8db4a999b78d59eba7d47be68819526762ef407d75989b4f47b29779abab58aeaeafd97405bf6140ffd7f1dd6a9875365a979efe3a38826329e53fe9feed2cabf695be96463412911c1cad679b6d0acc935202919ed91e3515386ff6ad3acecf4eae177c7b75baff459df5e0e36d3c2b0b0f82862aab65e1583b687bc55679001302897de6243345b7efa511d4b30d6651c31496eb2be77708d01f3e2e7b3e0b812c40e24ec7ca2287e733a2f79cb35237ced253a21ffe3e4e2c3b6de3ca0c0d0b82b95a92fc5c27d9e0124d7cbd34d745c4bae88bfd1be9b9bb33d6d8e907ea062323d726f1440006a68dab59a33226787f146dc57ef42f47c6cfe8e6d30939ea2c682021775ba644c2ea6ec59c532d : ℤ) + 5 = 0x9ba676b246e5f54ea21e5c3c08f1b235d52c4448358d2cd20c6c9f3b51bfee8727c52a517daff7cffe0699b3ed3b890e811c6daf923f1422e0dcb56dcb25188f69221641376cd4229951ae2c05b9f9c67fce1bd30f37633b9c808bb7dee577c91226d27fde285aa8fe92d11c40169a55acdd849a95260f43ec819e168da926454cf2d13fd22b1d8c5d0f932fae9da454b8a0b7562830bee4e57b9432a0be1f9f2d8db4a999b78d59eba7d47be68819526762ef407d75989b4f47b29779abab58aeaeafd97405bf6140ffd7f1dd6a9875365a979efe3a38826329e53fe9feed2cabf695be96463412911c1cad679b6d0acc935202919ed91e3515386ff6ad3acecf4eae177c7b75baff459df5e0e36d3c2b0b0f82862aab65e1583b687bc55679001302897de6243345b7efa511d4b30d6651c31496eb2be77708d01f3e2e7b3e0b812c40e24ec7ca2287e733a2f79cb35237ced253a21ffe3e4e2c3b6de3ca0c0d0b82b95a92fc5c27d9e0124d7cbd34d745c4bae88bfd1be9b9bb33d6d8e907ea062323d726f1440006a68dab59a33226787f146dc57ef42f47c6cfe8e6d30939ea2c682021775ba644c2ea6ec59c5332 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0090 :
    betaHardy (catalogLo (89 : Fin 1000)) * betaHardy (catalogHi (89 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
