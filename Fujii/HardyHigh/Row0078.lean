import Fujii.HardyHigh.Row0078Part00
import Fujii.HardyHigh.Row0078Part01
import Fujii.HardyHigh.Row0078Part02
import Fujii.HardyHigh.Row0078Part03
import Fujii.HardyHigh.Row0078Part04
import Fujii.HardyHigh.Row0078Part05
import Fujii.HardyHigh.Row0078Part06
import Fujii.HardyHigh.Row0078Part07
import Fujii.HardyHigh.Row0078Part08
import Fujii.HardyHigh.Row0078Part09
import Fujii.HardyHigh.Row0078Part10
import Fujii.HardyHigh.Row0078Part11
import Fujii.HardyHigh.Row0078Part12
import Fujii.HardyHigh.Row0078Part13
import Fujii.HardyHigh.Row0078Part14
import Fujii.HardyHigh.Row0078Part15
import Fujii.HardyHigh.Row0078Part16
import Fujii.HardyHigh.Row0078Part17
import Fujii.HardyHigh.Row0078Part18
import Fujii.HardyHigh.Row0078Part19
import Fujii.HardyHigh.Row0078Part20
import Fujii.HardyHigh.Row0078Part21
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
  ⟨highNodesPart00, Row0078Part00.lo⟩,
  ⟨highNodesPart01, Row0078Part01.lo⟩,
  ⟨highNodesPart02, Row0078Part02.lo⟩,
  ⟨highNodesPart03, Row0078Part03.lo⟩,
  ⟨highNodesPart04, Row0078Part04.lo⟩,
  ⟨highNodesPart05, Row0078Part05.lo⟩,
  ⟨highNodesPart06, Row0078Part06.lo⟩,
  ⟨highNodesPart07, Row0078Part07.lo⟩,
  ⟨highNodesPart08, Row0078Part08.lo⟩,
  ⟨highNodesPart09, Row0078Part09.lo⟩,
  ⟨highNodesPart10, Row0078Part10.lo⟩,
  ⟨highNodesPart11, Row0078Part11.lo⟩,
  ⟨highNodesPart12, Row0078Part12.lo⟩,
  ⟨highNodesPart13, Row0078Part13.lo⟩,
  ⟨highNodesPart14, Row0078Part14.lo⟩,
  ⟨highNodesPart15, Row0078Part15.lo⟩,
  ⟨highNodesPart16, Row0078Part16.lo⟩,
  ⟨highNodesPart17, Row0078Part17.lo⟩,
  ⟨highNodesPart18, Row0078Part18.lo⟩,
  ⟨highNodesPart19, Row0078Part19.lo⟩,
  ⟨highNodesPart20, Row0078Part20.lo⟩,
  ⟨highNodesPart21, Row0078Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x8ac00ba5637e967c94528982284353ceab12c917f40a45c97e7ef5f81a0e976e78c9cf2fba60b935c882664062a4e089e68881a3056ff13d29485c6ac6a55a9cd17d37019da19c798c074f98f70de78b8eeeb051940bc51bcc045e69eebee38d85432f4d7b81a94564f1abdbd5bdb234186d5e8ab3231d94b6b467bb276b6809886baa32b9a3061deaae858ab0ee8aa024bea57aeff67e5075f3ec981c5bff232e03cc8fb912d370c941b1ce6e8b97229c33d56f19f83793608ff6625af80bee71c44649b0bab5bf14e66270dd31c93680a366fd9ea03f485e242dd417058fc35f0098828cffebe41542b6324b0c67bfc32eb879de9b02ef3481fc29c2e82d5a61429a3c43c42192af985d701c4210f9521ac7d9ff555cd3fd77a4a59b550be72edb0fe8a580c9b4380c03dce18d2eaa2ae14e47fe3d384db056e86092e2a7d5544ef4c04788e0e987ab108073b7c321529155c4c52ebb05f5a80b261ef0cc7f779cd94ed821793f19d65dce6b38034d3d05c8fd8d78014e5887ca984caf1978e1d0ac0d637f7cd0d4e3fb0a57505f18f112e78271687b14fc0e498244fc572974fa656851b171155f37d59bd329bf9a8b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0078Part00.lo_sum,
    Row0078Part01.lo_sum,
    Row0078Part02.lo_sum,
    Row0078Part03.lo_sum,
    Row0078Part04.lo_sum,
    Row0078Part05.lo_sum,
    Row0078Part06.lo_sum,
    Row0078Part07.lo_sum,
    Row0078Part08.lo_sum,
    Row0078Part09.lo_sum,
    Row0078Part10.lo_sum,
    Row0078Part11.lo_sum,
    Row0078Part12.lo_sum,
    Row0078Part13.lo_sum,
    Row0078Part14.lo_sum,
    Row0078Part15.lo_sum,
    Row0078Part16.lo_sum,
    Row0078Part17.lo_sum,
    Row0078Part18.lo_sum,
    Row0078Part19.lo_sum,
    Row0078Part20.lo_sum,
    Row0078Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0078Part00.hi⟩,
  ⟨highNodesPart01, Row0078Part01.hi⟩,
  ⟨highNodesPart02, Row0078Part02.hi⟩,
  ⟨highNodesPart03, Row0078Part03.hi⟩,
  ⟨highNodesPart04, Row0078Part04.hi⟩,
  ⟨highNodesPart05, Row0078Part05.hi⟩,
  ⟨highNodesPart06, Row0078Part06.hi⟩,
  ⟨highNodesPart07, Row0078Part07.hi⟩,
  ⟨highNodesPart08, Row0078Part08.hi⟩,
  ⟨highNodesPart09, Row0078Part09.hi⟩,
  ⟨highNodesPart10, Row0078Part10.hi⟩,
  ⟨highNodesPart11, Row0078Part11.hi⟩,
  ⟨highNodesPart12, Row0078Part12.hi⟩,
  ⟨highNodesPart13, Row0078Part13.hi⟩,
  ⟨highNodesPart14, Row0078Part14.hi⟩,
  ⟨highNodesPart15, Row0078Part15.hi⟩,
  ⟨highNodesPart16, Row0078Part16.hi⟩,
  ⟨highNodesPart17, Row0078Part17.hi⟩,
  ⟨highNodesPart18, Row0078Part18.hi⟩,
  ⟨highNodesPart19, Row0078Part19.hi⟩,
  ⟨highNodesPart20, Row0078Part20.hi⟩,
  ⟨highNodesPart21, Row0078Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x8ac00ba5637e967c94528982284353ceab12c917f40a45c97e7ef5f81a0e976e78c9cf2fba60b935c882664062a4e089e68881a3056ff13d29485c6ac6a55a9cd17d37019da19c798c074f98f70de78b8eeeb051940bc51bcc045e69eebee38d85432f4d7b81a94564f1abdbd5bdb234186d5e8ab3231d94b6b467bb276b6809886baa32b9a3061deaae858ab0ee8aa024bea57aeff67e5075f3ec981c5bff232e03cc8fb912d370c941b1ce6e8b97229c33d56f19f83793608ff6625af80bee71c44649b0bab5bf14e66270dd31c93680a366fd9ea03f485e242dd417058fc35f0098828cffebe41542b6324b0c67bfc32eb879de9b02ef3481fc29c2e82d5a61429a3c43c42192af985d701c4210f9521ac7d9ff555cd3fd77a4a59b550be72edb0fe8a580c9b4380c03dce18d2eaa2ae14e47fe3d384db056e86092e2a7d5544ef4c04788e0e987ab108073b7c321529155c4c52ebb05f5a80b261ef0cc7f779cd94ed821793f19d65dce6b38034d3d05c8fd8d78014e5887ca984caf1978e1d0ac0d637f7cd0d4e3fb0a57505f18f112e78271687b14fc0e498244fc572974fa656851b171155f37d59bd329bf9a90 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0078Part00.hi_sum,
    Row0078Part01.hi_sum,
    Row0078Part02.hi_sum,
    Row0078Part03.hi_sum,
    Row0078Part04.hi_sum,
    Row0078Part05.hi_sum,
    Row0078Part06.hi_sum,
    Row0078Part07.hi_sum,
    Row0078Part08.hi_sum,
    Row0078Part09.hi_sum,
    Row0078Part10.hi_sum,
    Row0078Part11.hi_sum,
    Row0078Part12.hi_sum,
    Row0078Part13.hi_sum,
    Row0078Part14.hi_sum,
    Row0078Part15.hi_sum,
    Row0078Part16.hi_sum,
    Row0078Part17.hi_sum,
    Row0078Part18.hi_sum,
    Row0078Part19.hi_sum,
    Row0078Part20.hi_sum,
    Row0078Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (77 : Fin 1000) = true := by
  have hlo : (rowAt (77 : Fin 1000).val).lo = 0x8ac00ba5637e967c94528982284353ceab12c917f40a45c97e7ef5f81a0e976e78c9cf2fba60b935c882664062a4e089e68881a3056ff13d29485c6ac6a55a9cd17d37019da19c798c074f98f70de78b8eeeb051940bc51bcc045e69eebee38d85432f4d7b81a94564f1abdbd5bdb234186d5e8ab3231d94b6b467bb276b6809886baa32b9a3061deaae858ab0ee8aa024bea57aeff67e5075f3ec981c5bff232e03cc8fb912d370c941b1ce6e8b97229c33d56f19f83793608ff6625af80bee71c44649b0bab5bf14e66270dd31c93680a366fd9ea03f485e242dd417058fc35f0098828cffebe41542b6324b0c67bfc32eb879de9b02ef3481fc29c2e82d5a61429a3c43c42192af985d701c4210f9521ac7d9ff555cd3fd77a4a59b550be72edb0fe8a580c9b4380c03dce18d2eaa2ae14e47fe3d384db056e86092e2a7d5544ef4c04788e0e987ab108073b7c321529155c4c52ebb05f5a80b261ef0cc7f779cd94ed821793f19d65dce6b38034d3d05c8fd8d78014e5887ca984caf1978e1d0ac0d637f7cd0d4e3fb0a57505f18f112e78271687b14fc0e498244fc572974fa656851b171155f37d59bd329bf9a8b := by decide +kernel
  have hden : bracketDen (focusAt (77 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x8ac00ba5637e967c94528982284353ceab12c917f40a45c97e7ef5f81a0e976e78c9cf2fba60b935c882664062a4e089e68881a3056ff13d29485c6ac6a55a9cd17d37019da19c798c074f98f70de78b8eeeb051940bc51bcc045e69eebee38d85432f4d7b81a94564f1abdbd5bdb234186d5e8ab3231d94b6b467bb276b6809886baa32b9a3061deaae858ab0ee8aa024bea57aeff67e5075f3ec981c5bff232e03cc8fb912d370c941b1ce6e8b97229c33d56f19f83793608ff6625af80bee71c44649b0bab5bf14e66270dd31c93680a366fd9ea03f485e242dd417058fc35f0098828cffebe41542b6324b0c67bfc32eb879de9b02ef3481fc29c2e82d5a61429a3c43c42192af985d701c4210f9521ac7d9ff555cd3fd77a4a59b550be72edb0fe8a580c9b4380c03dce18d2eaa2ae14e47fe3d384db056e86092e2a7d5544ef4c04788e0e987ab108073b7c321529155c4c52ebb05f5a80b261ef0cc7f779cd94ed821793f19d65dce6b38034d3d05c8fd8d78014e5887ca984caf1978e1d0ac0d637f7cd0d4e3fb0a57505f18f112e78271687b14fc0e498244fc572974fa656851b171155f37d59bd329bf9a8b : ℤ) + 5 = 0x8ac00ba5637e967c94528982284353ceab12c917f40a45c97e7ef5f81a0e976e78c9cf2fba60b935c882664062a4e089e68881a3056ff13d29485c6ac6a55a9cd17d37019da19c798c074f98f70de78b8eeeb051940bc51bcc045e69eebee38d85432f4d7b81a94564f1abdbd5bdb234186d5e8ab3231d94b6b467bb276b6809886baa32b9a3061deaae858ab0ee8aa024bea57aeff67e5075f3ec981c5bff232e03cc8fb912d370c941b1ce6e8b97229c33d56f19f83793608ff6625af80bee71c44649b0bab5bf14e66270dd31c93680a366fd9ea03f485e242dd417058fc35f0098828cffebe41542b6324b0c67bfc32eb879de9b02ef3481fc29c2e82d5a61429a3c43c42192af985d701c4210f9521ac7d9ff555cd3fd77a4a59b550be72edb0fe8a580c9b4380c03dce18d2eaa2ae14e47fe3d384db056e86092e2a7d5544ef4c04788e0e987ab108073b7c321529155c4c52ebb05f5a80b261ef0cc7f779cd94ed821793f19d65dce6b38034d3d05c8fd8d78014e5887ca984caf1978e1d0ac0d637f7cd0d4e3fb0a57505f18f112e78271687b14fc0e498244fc572974fa656851b171155f37d59bd329bf9a90 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0078 :
    betaHardy (catalogLo (77 : Fin 1000)) * betaHardy (catalogHi (77 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
