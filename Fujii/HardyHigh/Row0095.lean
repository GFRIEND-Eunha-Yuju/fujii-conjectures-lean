import Fujii.HardyHigh.Row0095Part00
import Fujii.HardyHigh.Row0095Part01
import Fujii.HardyHigh.Row0095Part02
import Fujii.HardyHigh.Row0095Part03
import Fujii.HardyHigh.Row0095Part04
import Fujii.HardyHigh.Row0095Part05
import Fujii.HardyHigh.Row0095Part06
import Fujii.HardyHigh.Row0095Part07
import Fujii.HardyHigh.Row0095Part08
import Fujii.HardyHigh.Row0095Part09
import Fujii.HardyHigh.Row0095Part10
import Fujii.HardyHigh.Row0095Part11
import Fujii.HardyHigh.Row0095Part12
import Fujii.HardyHigh.Row0095Part13
import Fujii.HardyHigh.Row0095Part14
import Fujii.HardyHigh.Row0095Part15
import Fujii.HardyHigh.Row0095Part16
import Fujii.HardyHigh.Row0095Part17
import Fujii.HardyHigh.Row0095Part18
import Fujii.HardyHigh.Row0095Part19
import Fujii.HardyHigh.Row0095Part20
import Fujii.HardyHigh.Row0095Part21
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
  ⟨highNodesPart00, Row0095Part00.lo⟩,
  ⟨highNodesPart01, Row0095Part01.lo⟩,
  ⟨highNodesPart02, Row0095Part02.lo⟩,
  ⟨highNodesPart03, Row0095Part03.lo⟩,
  ⟨highNodesPart04, Row0095Part04.lo⟩,
  ⟨highNodesPart05, Row0095Part05.lo⟩,
  ⟨highNodesPart06, Row0095Part06.lo⟩,
  ⟨highNodesPart07, Row0095Part07.lo⟩,
  ⟨highNodesPart08, Row0095Part08.lo⟩,
  ⟨highNodesPart09, Row0095Part09.lo⟩,
  ⟨highNodesPart10, Row0095Part10.lo⟩,
  ⟨highNodesPart11, Row0095Part11.lo⟩,
  ⟨highNodesPart12, Row0095Part12.lo⟩,
  ⟨highNodesPart13, Row0095Part13.lo⟩,
  ⟨highNodesPart14, Row0095Part14.lo⟩,
  ⟨highNodesPart15, Row0095Part15.lo⟩,
  ⟨highNodesPart16, Row0095Part16.lo⟩,
  ⟨highNodesPart17, Row0095Part17.lo⟩,
  ⟨highNodesPart18, Row0095Part18.lo⟩,
  ⟨highNodesPart19, Row0095Part19.lo⟩,
  ⟨highNodesPart20, Row0095Part20.lo⟩,
  ⟨highNodesPart21, Row0095Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa290e86f93d6419acbcd4840cc92d48d4c4ac4071d79092cbb1de1409d6d19da3d45ee45ef5a0bc37a024c983555985cf71ef3e12eda8cee66afdf3cde53e67138ac2e0dabad1c1f77c52be69170a4326f78b6582bad0a55725939534960669c80cbcab147afd7e9546c8a4a96e957a1b0987e1c7b4018cc37e56ede55b8a1556137dc95421b9ff54bde528658cd881250935b802cd036e9795175a53ac0ac9914bd99c724b9cee5d91e40c396fb0f31de0b6182f91b8aba3f50ea3f029bf85650a3deea86799314ba81d253c1dc87fd0f2470d72e0535606ebeba38bc51fac97f339c05f609f1021b66b28e06d745b75af5c2491f6beedf1f436c15598b7cbaff30abadad4498b429e3bd2d5e6412fcf6af16b1ee86d175fd4eab0b9ead380e6606be135f1ca6f107e4a9ae72a9b00ec63f94e5f967a4d5aa0b8ee2d71441c726316d14e469258df46b7763ea1cac8ab5d7b3d6ef624cd95305e296631f60e201fa2c943a0db611c899a40334cbd4b9790564054f1548e6973b5aa4d436eba126585d49e3a2253fb504d80fb004f3d798123df3508514b943d70be0f1cf0ea732dc6019ea422a5f4cf177cb48b990133b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0095Part00.lo_sum,
    Row0095Part01.lo_sum,
    Row0095Part02.lo_sum,
    Row0095Part03.lo_sum,
    Row0095Part04.lo_sum,
    Row0095Part05.lo_sum,
    Row0095Part06.lo_sum,
    Row0095Part07.lo_sum,
    Row0095Part08.lo_sum,
    Row0095Part09.lo_sum,
    Row0095Part10.lo_sum,
    Row0095Part11.lo_sum,
    Row0095Part12.lo_sum,
    Row0095Part13.lo_sum,
    Row0095Part14.lo_sum,
    Row0095Part15.lo_sum,
    Row0095Part16.lo_sum,
    Row0095Part17.lo_sum,
    Row0095Part18.lo_sum,
    Row0095Part19.lo_sum,
    Row0095Part20.lo_sum,
    Row0095Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0095Part00.hi⟩,
  ⟨highNodesPart01, Row0095Part01.hi⟩,
  ⟨highNodesPart02, Row0095Part02.hi⟩,
  ⟨highNodesPart03, Row0095Part03.hi⟩,
  ⟨highNodesPart04, Row0095Part04.hi⟩,
  ⟨highNodesPart05, Row0095Part05.hi⟩,
  ⟨highNodesPart06, Row0095Part06.hi⟩,
  ⟨highNodesPart07, Row0095Part07.hi⟩,
  ⟨highNodesPart08, Row0095Part08.hi⟩,
  ⟨highNodesPart09, Row0095Part09.hi⟩,
  ⟨highNodesPart10, Row0095Part10.hi⟩,
  ⟨highNodesPart11, Row0095Part11.hi⟩,
  ⟨highNodesPart12, Row0095Part12.hi⟩,
  ⟨highNodesPart13, Row0095Part13.hi⟩,
  ⟨highNodesPart14, Row0095Part14.hi⟩,
  ⟨highNodesPart15, Row0095Part15.hi⟩,
  ⟨highNodesPart16, Row0095Part16.hi⟩,
  ⟨highNodesPart17, Row0095Part17.hi⟩,
  ⟨highNodesPart18, Row0095Part18.hi⟩,
  ⟨highNodesPart19, Row0095Part19.hi⟩,
  ⟨highNodesPart20, Row0095Part20.hi⟩,
  ⟨highNodesPart21, Row0095Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa290e86f93d6419acbcd4840cc92d48d4c4ac4071d79092cbb1de1409d6d19da3d45ee45ef5a0bc37a024c983555985cf71ef3e12eda8cee66afdf3cde53e67138ac2e0dabad1c1f77c52be69170a4326f78b6582bad0a55725939534960669c80cbcab147afd7e9546c8a4a96e957a1b0987e1c7b4018cc37e56ede55b8a1556137dc95421b9ff54bde528658cd881250935b802cd036e9795175a53ac0ac9914bd99c724b9cee5d91e40c396fb0f31de0b6182f91b8aba3f50ea3f029bf85650a3deea86799314ba81d253c1dc87fd0f2470d72e0535606ebeba38bc51fac97f339c05f609f1021b66b28e06d745b75af5c2491f6beedf1f436c15598b7cbaff30abadad4498b429e3bd2d5e6412fcf6af16b1ee86d175fd4eab0b9ead380e6606be135f1ca6f107e4a9ae72a9b00ec63f94e5f967a4d5aa0b8ee2d71441c726316d14e469258df46b7763ea1cac8ab5d7b3d6ef624cd95305e296631f60e201fa2c943a0db611c899a40334cbd4b9790564054f1548e6973b5aa4d436eba126585d49e3a2253fb504d80fb004f3d798123df3508514b943d70be0f1cf0ea732dc6019ea422a5f4cf177cb48b9901340 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0095Part00.hi_sum,
    Row0095Part01.hi_sum,
    Row0095Part02.hi_sum,
    Row0095Part03.hi_sum,
    Row0095Part04.hi_sum,
    Row0095Part05.hi_sum,
    Row0095Part06.hi_sum,
    Row0095Part07.hi_sum,
    Row0095Part08.hi_sum,
    Row0095Part09.hi_sum,
    Row0095Part10.hi_sum,
    Row0095Part11.hi_sum,
    Row0095Part12.hi_sum,
    Row0095Part13.hi_sum,
    Row0095Part14.hi_sum,
    Row0095Part15.hi_sum,
    Row0095Part16.hi_sum,
    Row0095Part17.hi_sum,
    Row0095Part18.hi_sum,
    Row0095Part19.hi_sum,
    Row0095Part20.hi_sum,
    Row0095Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (94 : Fin 1000) = true := by
  have hlo : (rowAt (94 : Fin 1000).val).lo = 0xa290e86f93d6419acbcd4840cc92d48d4c4ac4071d79092cbb1de1409d6d19da3d45ee45ef5a0bc37a024c983555985cf71ef3e12eda8cee66afdf3cde53e67138ac2e0dabad1c1f77c52be69170a4326f78b6582bad0a55725939534960669c80cbcab147afd7e9546c8a4a96e957a1b0987e1c7b4018cc37e56ede55b8a1556137dc95421b9ff54bde528658cd881250935b802cd036e9795175a53ac0ac9914bd99c724b9cee5d91e40c396fb0f31de0b6182f91b8aba3f50ea3f029bf85650a3deea86799314ba81d253c1dc87fd0f2470d72e0535606ebeba38bc51fac97f339c05f609f1021b66b28e06d745b75af5c2491f6beedf1f436c15598b7cbaff30abadad4498b429e3bd2d5e6412fcf6af16b1ee86d175fd4eab0b9ead380e6606be135f1ca6f107e4a9ae72a9b00ec63f94e5f967a4d5aa0b8ee2d71441c726316d14e469258df46b7763ea1cac8ab5d7b3d6ef624cd95305e296631f60e201fa2c943a0db611c899a40334cbd4b9790564054f1548e6973b5aa4d436eba126585d49e3a2253fb504d80fb004f3d798123df3508514b943d70be0f1cf0ea732dc6019ea422a5f4cf177cb48b990133b := by decide +kernel
  have hden : bracketDen (focusAt (94 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa290e86f93d6419acbcd4840cc92d48d4c4ac4071d79092cbb1de1409d6d19da3d45ee45ef5a0bc37a024c983555985cf71ef3e12eda8cee66afdf3cde53e67138ac2e0dabad1c1f77c52be69170a4326f78b6582bad0a55725939534960669c80cbcab147afd7e9546c8a4a96e957a1b0987e1c7b4018cc37e56ede55b8a1556137dc95421b9ff54bde528658cd881250935b802cd036e9795175a53ac0ac9914bd99c724b9cee5d91e40c396fb0f31de0b6182f91b8aba3f50ea3f029bf85650a3deea86799314ba81d253c1dc87fd0f2470d72e0535606ebeba38bc51fac97f339c05f609f1021b66b28e06d745b75af5c2491f6beedf1f436c15598b7cbaff30abadad4498b429e3bd2d5e6412fcf6af16b1ee86d175fd4eab0b9ead380e6606be135f1ca6f107e4a9ae72a9b00ec63f94e5f967a4d5aa0b8ee2d71441c726316d14e469258df46b7763ea1cac8ab5d7b3d6ef624cd95305e296631f60e201fa2c943a0db611c899a40334cbd4b9790564054f1548e6973b5aa4d436eba126585d49e3a2253fb504d80fb004f3d798123df3508514b943d70be0f1cf0ea732dc6019ea422a5f4cf177cb48b990133b : ℤ) + 5 = 0xa290e86f93d6419acbcd4840cc92d48d4c4ac4071d79092cbb1de1409d6d19da3d45ee45ef5a0bc37a024c983555985cf71ef3e12eda8cee66afdf3cde53e67138ac2e0dabad1c1f77c52be69170a4326f78b6582bad0a55725939534960669c80cbcab147afd7e9546c8a4a96e957a1b0987e1c7b4018cc37e56ede55b8a1556137dc95421b9ff54bde528658cd881250935b802cd036e9795175a53ac0ac9914bd99c724b9cee5d91e40c396fb0f31de0b6182f91b8aba3f50ea3f029bf85650a3deea86799314ba81d253c1dc87fd0f2470d72e0535606ebeba38bc51fac97f339c05f609f1021b66b28e06d745b75af5c2491f6beedf1f436c15598b7cbaff30abadad4498b429e3bd2d5e6412fcf6af16b1ee86d175fd4eab0b9ead380e6606be135f1ca6f107e4a9ae72a9b00ec63f94e5f967a4d5aa0b8ee2d71441c726316d14e469258df46b7763ea1cac8ab5d7b3d6ef624cd95305e296631f60e201fa2c943a0db611c899a40334cbd4b9790564054f1548e6973b5aa4d436eba126585d49e3a2253fb504d80fb004f3d798123df3508514b943d70be0f1cf0ea732dc6019ea422a5f4cf177cb48b9901340 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0095 :
    betaHardy (catalogLo (94 : Fin 1000)) * betaHardy (catalogHi (94 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
