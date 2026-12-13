import Fujii.HardyHigh.Row0157Part00
import Fujii.HardyHigh.Row0157Part01
import Fujii.HardyHigh.Row0157Part02
import Fujii.HardyHigh.Row0157Part03
import Fujii.HardyHigh.Row0157Part04
import Fujii.HardyHigh.Row0157Part05
import Fujii.HardyHigh.Row0157Part06
import Fujii.HardyHigh.Row0157Part07
import Fujii.HardyHigh.Row0157Part08
import Fujii.HardyHigh.Row0157Part09
import Fujii.HardyHigh.Row0157Part10
import Fujii.HardyHigh.Row0157Part11
import Fujii.HardyHigh.Row0157Part12
import Fujii.HardyHigh.Row0157Part13
import Fujii.HardyHigh.Row0157Part14
import Fujii.HardyHigh.Row0157Part15
import Fujii.HardyHigh.Row0157Part16
import Fujii.HardyHigh.Row0157Part17
import Fujii.HardyHigh.Row0157Part18
import Fujii.HardyHigh.Row0157Part19
import Fujii.HardyHigh.Row0157Part20
import Fujii.HardyHigh.Row0157Part21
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
  ⟨highNodesPart00, Row0157Part00.lo⟩,
  ⟨highNodesPart01, Row0157Part01.lo⟩,
  ⟨highNodesPart02, Row0157Part02.lo⟩,
  ⟨highNodesPart03, Row0157Part03.lo⟩,
  ⟨highNodesPart04, Row0157Part04.lo⟩,
  ⟨highNodesPart05, Row0157Part05.lo⟩,
  ⟨highNodesPart06, Row0157Part06.lo⟩,
  ⟨highNodesPart07, Row0157Part07.lo⟩,
  ⟨highNodesPart08, Row0157Part08.lo⟩,
  ⟨highNodesPart09, Row0157Part09.lo⟩,
  ⟨highNodesPart10, Row0157Part10.lo⟩,
  ⟨highNodesPart11, Row0157Part11.lo⟩,
  ⟨highNodesPart12, Row0157Part12.lo⟩,
  ⟨highNodesPart13, Row0157Part13.lo⟩,
  ⟨highNodesPart14, Row0157Part14.lo⟩,
  ⟨highNodesPart15, Row0157Part15.lo⟩,
  ⟨highNodesPart16, Row0157Part16.lo⟩,
  ⟨highNodesPart17, Row0157Part17.lo⟩,
  ⟨highNodesPart18, Row0157Part18.lo⟩,
  ⟨highNodesPart19, Row0157Part19.lo⟩,
  ⟨highNodesPart20, Row0157Part20.lo⟩,
  ⟨highNodesPart21, Row0157Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf33a9b3bda030d0c2670ea31032d363946123a3d8321ad4325721000c166cccc91274fe3151f5347febea60d687c27e953f7f6535aa057a3c6ecb381e4acd3e4c28e24827ab5050c357c20915961925c2224e2c94186c2dfda0863ab6e4c8f7c284cf48111a80d9766ecba8003e992c37eaa42fb4ebc21cb3d5c53ebd5407c7adeb53071796959f237bb3268c9b844098c60868b7008c3e1323c2312e2276e753c28e908467b190a25961d75d5eacb3c2dc7146182c4a1dbdf7445d0e43ca90d52a73a4a16dbe9527fa33ebc2337a2a689211ccf3bb141701a527814264c2094338d585a7b171af4b001b1d096132a7062cb47ef5d3bfbdf37296f18d36106c8f0456ba9f5777dbda7f67515248271fac6687993050ca267e5b734bf964176513c45f7247ff882560c5c2d82ad79a72e399c484bd186a341404721aa58c17d34d670027087cfa7340739899cc96a24bd713cb1d1e242fa34d8f6e1e26d36dc9396b986d77f696449c11bfd8e217a291d962e70f27f73ec670c8087cfbea0b5a06f0872d7e4f6d79ecc50ec8ad4699447dcf4b5a75c28f69739c4e20dae9c787181cf461e07bdfeced837351ffb527bd42a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0157Part00.lo_sum,
    Row0157Part01.lo_sum,
    Row0157Part02.lo_sum,
    Row0157Part03.lo_sum,
    Row0157Part04.lo_sum,
    Row0157Part05.lo_sum,
    Row0157Part06.lo_sum,
    Row0157Part07.lo_sum,
    Row0157Part08.lo_sum,
    Row0157Part09.lo_sum,
    Row0157Part10.lo_sum,
    Row0157Part11.lo_sum,
    Row0157Part12.lo_sum,
    Row0157Part13.lo_sum,
    Row0157Part14.lo_sum,
    Row0157Part15.lo_sum,
    Row0157Part16.lo_sum,
    Row0157Part17.lo_sum,
    Row0157Part18.lo_sum,
    Row0157Part19.lo_sum,
    Row0157Part20.lo_sum,
    Row0157Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0157Part00.hi⟩,
  ⟨highNodesPart01, Row0157Part01.hi⟩,
  ⟨highNodesPart02, Row0157Part02.hi⟩,
  ⟨highNodesPart03, Row0157Part03.hi⟩,
  ⟨highNodesPart04, Row0157Part04.hi⟩,
  ⟨highNodesPart05, Row0157Part05.hi⟩,
  ⟨highNodesPart06, Row0157Part06.hi⟩,
  ⟨highNodesPart07, Row0157Part07.hi⟩,
  ⟨highNodesPart08, Row0157Part08.hi⟩,
  ⟨highNodesPart09, Row0157Part09.hi⟩,
  ⟨highNodesPart10, Row0157Part10.hi⟩,
  ⟨highNodesPart11, Row0157Part11.hi⟩,
  ⟨highNodesPart12, Row0157Part12.hi⟩,
  ⟨highNodesPart13, Row0157Part13.hi⟩,
  ⟨highNodesPart14, Row0157Part14.hi⟩,
  ⟨highNodesPart15, Row0157Part15.hi⟩,
  ⟨highNodesPart16, Row0157Part16.hi⟩,
  ⟨highNodesPart17, Row0157Part17.hi⟩,
  ⟨highNodesPart18, Row0157Part18.hi⟩,
  ⟨highNodesPart19, Row0157Part19.hi⟩,
  ⟨highNodesPart20, Row0157Part20.hi⟩,
  ⟨highNodesPart21, Row0157Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf33a9b3bda030d0c2670ea31032d363946123a3d8321ad4325721000c166cccc91274fe3151f5347febea60d687c27e953f7f6535aa057a3c6ecb381e4acd3e4c28e24827ab5050c357c20915961925c2224e2c94186c2dfda0863ab6e4c8f7c284cf48111a80d9766ecba8003e992c37eaa42fb4ebc21cb3d5c53ebd5407c7adeb53071796959f237bb3268c9b844098c60868b7008c3e1323c2312e2276e753c28e908467b190a25961d75d5eacb3c2dc7146182c4a1dbdf7445d0e43ca90d52a73a4a16dbe9527fa33ebc2337a2a689211ccf3bb141701a527814264c2094338d585a7b171af4b001b1d096132a7062cb47ef5d3bfbdf37296f18d36106c8f0456ba9f5777dbda7f67515248271fac6687993050ca267e5b734bf964176513c45f7247ff882560c5c2d82ad79a72e399c484bd186a341404721aa58c17d34d670027087cfa7340739899cc96a24bd713cb1d1e242fa34d8f6e1e26d36dc9396b986d77f696449c11bfd8e217a291d962e70f27f73ec670c8087cfbea0b5a06f0872d7e4f6d79ecc50ec8ad4699447dcf4b5a75c28f69739c4e20dae9c787181cf461e07bdfeced837351ffb527bd42f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0157Part00.hi_sum,
    Row0157Part01.hi_sum,
    Row0157Part02.hi_sum,
    Row0157Part03.hi_sum,
    Row0157Part04.hi_sum,
    Row0157Part05.hi_sum,
    Row0157Part06.hi_sum,
    Row0157Part07.hi_sum,
    Row0157Part08.hi_sum,
    Row0157Part09.hi_sum,
    Row0157Part10.hi_sum,
    Row0157Part11.hi_sum,
    Row0157Part12.hi_sum,
    Row0157Part13.hi_sum,
    Row0157Part14.hi_sum,
    Row0157Part15.hi_sum,
    Row0157Part16.hi_sum,
    Row0157Part17.hi_sum,
    Row0157Part18.hi_sum,
    Row0157Part19.hi_sum,
    Row0157Part20.hi_sum,
    Row0157Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (156 : Fin 1000) = true := by
  have hlo : (rowAt (156 : Fin 1000).val).lo = 0xf33a9b3bda030d0c2670ea31032d363946123a3d8321ad4325721000c166cccc91274fe3151f5347febea60d687c27e953f7f6535aa057a3c6ecb381e4acd3e4c28e24827ab5050c357c20915961925c2224e2c94186c2dfda0863ab6e4c8f7c284cf48111a80d9766ecba8003e992c37eaa42fb4ebc21cb3d5c53ebd5407c7adeb53071796959f237bb3268c9b844098c60868b7008c3e1323c2312e2276e753c28e908467b190a25961d75d5eacb3c2dc7146182c4a1dbdf7445d0e43ca90d52a73a4a16dbe9527fa33ebc2337a2a689211ccf3bb141701a527814264c2094338d585a7b171af4b001b1d096132a7062cb47ef5d3bfbdf37296f18d36106c8f0456ba9f5777dbda7f67515248271fac6687993050ca267e5b734bf964176513c45f7247ff882560c5c2d82ad79a72e399c484bd186a341404721aa58c17d34d670027087cfa7340739899cc96a24bd713cb1d1e242fa34d8f6e1e26d36dc9396b986d77f696449c11bfd8e217a291d962e70f27f73ec670c8087cfbea0b5a06f0872d7e4f6d79ecc50ec8ad4699447dcf4b5a75c28f69739c4e20dae9c787181cf461e07bdfeced837351ffb527bd42a := by decide +kernel
  have hden : bracketDen (focusAt (156 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf33a9b3bda030d0c2670ea31032d363946123a3d8321ad4325721000c166cccc91274fe3151f5347febea60d687c27e953f7f6535aa057a3c6ecb381e4acd3e4c28e24827ab5050c357c20915961925c2224e2c94186c2dfda0863ab6e4c8f7c284cf48111a80d9766ecba8003e992c37eaa42fb4ebc21cb3d5c53ebd5407c7adeb53071796959f237bb3268c9b844098c60868b7008c3e1323c2312e2276e753c28e908467b190a25961d75d5eacb3c2dc7146182c4a1dbdf7445d0e43ca90d52a73a4a16dbe9527fa33ebc2337a2a689211ccf3bb141701a527814264c2094338d585a7b171af4b001b1d096132a7062cb47ef5d3bfbdf37296f18d36106c8f0456ba9f5777dbda7f67515248271fac6687993050ca267e5b734bf964176513c45f7247ff882560c5c2d82ad79a72e399c484bd186a341404721aa58c17d34d670027087cfa7340739899cc96a24bd713cb1d1e242fa34d8f6e1e26d36dc9396b986d77f696449c11bfd8e217a291d962e70f27f73ec670c8087cfbea0b5a06f0872d7e4f6d79ecc50ec8ad4699447dcf4b5a75c28f69739c4e20dae9c787181cf461e07bdfeced837351ffb527bd42a : ℤ) + 5 = 0xf33a9b3bda030d0c2670ea31032d363946123a3d8321ad4325721000c166cccc91274fe3151f5347febea60d687c27e953f7f6535aa057a3c6ecb381e4acd3e4c28e24827ab5050c357c20915961925c2224e2c94186c2dfda0863ab6e4c8f7c284cf48111a80d9766ecba8003e992c37eaa42fb4ebc21cb3d5c53ebd5407c7adeb53071796959f237bb3268c9b844098c60868b7008c3e1323c2312e2276e753c28e908467b190a25961d75d5eacb3c2dc7146182c4a1dbdf7445d0e43ca90d52a73a4a16dbe9527fa33ebc2337a2a689211ccf3bb141701a527814264c2094338d585a7b171af4b001b1d096132a7062cb47ef5d3bfbdf37296f18d36106c8f0456ba9f5777dbda7f67515248271fac6687993050ca267e5b734bf964176513c45f7247ff882560c5c2d82ad79a72e399c484bd186a341404721aa58c17d34d670027087cfa7340739899cc96a24bd713cb1d1e242fa34d8f6e1e26d36dc9396b986d77f696449c11bfd8e217a291d962e70f27f73ec670c8087cfbea0b5a06f0872d7e4f6d79ecc50ec8ad4699447dcf4b5a75c28f69739c4e20dae9c787181cf461e07bdfeced837351ffb527bd42f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0157 :
    betaHardy (catalogLo (156 : Fin 1000)) * betaHardy (catalogHi (156 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
