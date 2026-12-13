import Fujii.HardyHigh.Row0140Part00
import Fujii.HardyHigh.Row0140Part01
import Fujii.HardyHigh.Row0140Part02
import Fujii.HardyHigh.Row0140Part03
import Fujii.HardyHigh.Row0140Part04
import Fujii.HardyHigh.Row0140Part05
import Fujii.HardyHigh.Row0140Part06
import Fujii.HardyHigh.Row0140Part07
import Fujii.HardyHigh.Row0140Part08
import Fujii.HardyHigh.Row0140Part09
import Fujii.HardyHigh.Row0140Part10
import Fujii.HardyHigh.Row0140Part11
import Fujii.HardyHigh.Row0140Part12
import Fujii.HardyHigh.Row0140Part13
import Fujii.HardyHigh.Row0140Part14
import Fujii.HardyHigh.Row0140Part15
import Fujii.HardyHigh.Row0140Part16
import Fujii.HardyHigh.Row0140Part17
import Fujii.HardyHigh.Row0140Part18
import Fujii.HardyHigh.Row0140Part19
import Fujii.HardyHigh.Row0140Part20
import Fujii.HardyHigh.Row0140Part21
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
  ⟨highNodesPart00, Row0140Part00.lo⟩,
  ⟨highNodesPart01, Row0140Part01.lo⟩,
  ⟨highNodesPart02, Row0140Part02.lo⟩,
  ⟨highNodesPart03, Row0140Part03.lo⟩,
  ⟨highNodesPart04, Row0140Part04.lo⟩,
  ⟨highNodesPart05, Row0140Part05.lo⟩,
  ⟨highNodesPart06, Row0140Part06.lo⟩,
  ⟨highNodesPart07, Row0140Part07.lo⟩,
  ⟨highNodesPart08, Row0140Part08.lo⟩,
  ⟨highNodesPart09, Row0140Part09.lo⟩,
  ⟨highNodesPart10, Row0140Part10.lo⟩,
  ⟨highNodesPart11, Row0140Part11.lo⟩,
  ⟨highNodesPart12, Row0140Part12.lo⟩,
  ⟨highNodesPart13, Row0140Part13.lo⟩,
  ⟨highNodesPart14, Row0140Part14.lo⟩,
  ⟨highNodesPart15, Row0140Part15.lo⟩,
  ⟨highNodesPart16, Row0140Part16.lo⟩,
  ⟨highNodesPart17, Row0140Part17.lo⟩,
  ⟨highNodesPart18, Row0140Part18.lo⟩,
  ⟨highNodesPart19, Row0140Part19.lo⟩,
  ⟨highNodesPart20, Row0140Part20.lo⟩,
  ⟨highNodesPart21, Row0140Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xddedb55adf68589a4db627e5a18ac966a8f7d18be22879e29d65a9b0ed8fa7aee61ef4e7d3ff8e49673c2c0fd62492a3e361e48cb1247a20e7fe2b7cf08782b128a65f40e5530d99df3bb6d7af9b0f0654965af970994f470b7b9d8604f6afa17e5a693c90051af0bffaceded172121279c2173cb940582bbbe2a0161fa2f7b446d1d768df542b2476ccf7788597733ce314f125c467438a17b5b6d2135fa7c5aeb8d140a0bb0ebb54e8bc713b1b2eeff651fa0b520f9b5a47bb427c1f619c1411b4a71d4b54cad03dd1fe0fac4b9aaed1908ad21e3e9bbd8ddf82ade683595a5897ab5eb95a5b8aafbbd5fcb105b5badc1e30ee6c9a5cd0811d6b5e2d7421dd0b515c61d29e62ab4582fbdf53e8c095302e0717e81e401c46ddd3d1adddff883e654401b89324be2ef9fa7ad09c609986aa6408c2039a0791b239e538126c27b709fe560f4a841f57ed2c665099c8091d38497835743f4c28d9c6f007186cc34a99f82a1022990fbd2eadab72ce091de846e1c6553544a7806b1192b9f6dd4d952c544f610c630f5e2e42d315ce30133f42999ad30903725fe012e5338dfdbd9ba83abbe3274b6a6461c8453e227e09ca (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0140Part00.lo_sum,
    Row0140Part01.lo_sum,
    Row0140Part02.lo_sum,
    Row0140Part03.lo_sum,
    Row0140Part04.lo_sum,
    Row0140Part05.lo_sum,
    Row0140Part06.lo_sum,
    Row0140Part07.lo_sum,
    Row0140Part08.lo_sum,
    Row0140Part09.lo_sum,
    Row0140Part10.lo_sum,
    Row0140Part11.lo_sum,
    Row0140Part12.lo_sum,
    Row0140Part13.lo_sum,
    Row0140Part14.lo_sum,
    Row0140Part15.lo_sum,
    Row0140Part16.lo_sum,
    Row0140Part17.lo_sum,
    Row0140Part18.lo_sum,
    Row0140Part19.lo_sum,
    Row0140Part20.lo_sum,
    Row0140Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0140Part00.hi⟩,
  ⟨highNodesPart01, Row0140Part01.hi⟩,
  ⟨highNodesPart02, Row0140Part02.hi⟩,
  ⟨highNodesPart03, Row0140Part03.hi⟩,
  ⟨highNodesPart04, Row0140Part04.hi⟩,
  ⟨highNodesPart05, Row0140Part05.hi⟩,
  ⟨highNodesPart06, Row0140Part06.hi⟩,
  ⟨highNodesPart07, Row0140Part07.hi⟩,
  ⟨highNodesPart08, Row0140Part08.hi⟩,
  ⟨highNodesPart09, Row0140Part09.hi⟩,
  ⟨highNodesPart10, Row0140Part10.hi⟩,
  ⟨highNodesPart11, Row0140Part11.hi⟩,
  ⟨highNodesPart12, Row0140Part12.hi⟩,
  ⟨highNodesPart13, Row0140Part13.hi⟩,
  ⟨highNodesPart14, Row0140Part14.hi⟩,
  ⟨highNodesPart15, Row0140Part15.hi⟩,
  ⟨highNodesPart16, Row0140Part16.hi⟩,
  ⟨highNodesPart17, Row0140Part17.hi⟩,
  ⟨highNodesPart18, Row0140Part18.hi⟩,
  ⟨highNodesPart19, Row0140Part19.hi⟩,
  ⟨highNodesPart20, Row0140Part20.hi⟩,
  ⟨highNodesPart21, Row0140Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xddedb55adf68589a4db627e5a18ac966a8f7d18be22879e29d65a9b0ed8fa7aee61ef4e7d3ff8e49673c2c0fd62492a3e361e48cb1247a20e7fe2b7cf08782b128a65f40e5530d99df3bb6d7af9b0f0654965af970994f470b7b9d8604f6afa17e5a693c90051af0bffaceded172121279c2173cb940582bbbe2a0161fa2f7b446d1d768df542b2476ccf7788597733ce314f125c467438a17b5b6d2135fa7c5aeb8d140a0bb0ebb54e8bc713b1b2eeff651fa0b520f9b5a47bb427c1f619c1411b4a71d4b54cad03dd1fe0fac4b9aaed1908ad21e3e9bbd8ddf82ade683595a5897ab5eb95a5b8aafbbd5fcb105b5badc1e30ee6c9a5cd0811d6b5e2d7421dd0b515c61d29e62ab4582fbdf53e8c095302e0717e81e401c46ddd3d1adddff883e654401b89324be2ef9fa7ad09c609986aa6408c2039a0791b239e538126c27b709fe560f4a841f57ed2c665099c8091d38497835743f4c28d9c6f007186cc34a99f82a1022990fbd2eadab72ce091de846e1c6553544a7806b1192b9f6dd4d952c544f610c630f5e2e42d315ce30133f42999ad30903725fe012e5338dfdbd9ba83abbe3274b6a6461c8453e227e09cf (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0140Part00.hi_sum,
    Row0140Part01.hi_sum,
    Row0140Part02.hi_sum,
    Row0140Part03.hi_sum,
    Row0140Part04.hi_sum,
    Row0140Part05.hi_sum,
    Row0140Part06.hi_sum,
    Row0140Part07.hi_sum,
    Row0140Part08.hi_sum,
    Row0140Part09.hi_sum,
    Row0140Part10.hi_sum,
    Row0140Part11.hi_sum,
    Row0140Part12.hi_sum,
    Row0140Part13.hi_sum,
    Row0140Part14.hi_sum,
    Row0140Part15.hi_sum,
    Row0140Part16.hi_sum,
    Row0140Part17.hi_sum,
    Row0140Part18.hi_sum,
    Row0140Part19.hi_sum,
    Row0140Part20.hi_sum,
    Row0140Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (139 : Fin 1000) = true := by
  have hlo : (rowAt (139 : Fin 1000).val).lo = 0xddedb55adf68589a4db627e5a18ac966a8f7d18be22879e29d65a9b0ed8fa7aee61ef4e7d3ff8e49673c2c0fd62492a3e361e48cb1247a20e7fe2b7cf08782b128a65f40e5530d99df3bb6d7af9b0f0654965af970994f470b7b9d8604f6afa17e5a693c90051af0bffaceded172121279c2173cb940582bbbe2a0161fa2f7b446d1d768df542b2476ccf7788597733ce314f125c467438a17b5b6d2135fa7c5aeb8d140a0bb0ebb54e8bc713b1b2eeff651fa0b520f9b5a47bb427c1f619c1411b4a71d4b54cad03dd1fe0fac4b9aaed1908ad21e3e9bbd8ddf82ade683595a5897ab5eb95a5b8aafbbd5fcb105b5badc1e30ee6c9a5cd0811d6b5e2d7421dd0b515c61d29e62ab4582fbdf53e8c095302e0717e81e401c46ddd3d1adddff883e654401b89324be2ef9fa7ad09c609986aa6408c2039a0791b239e538126c27b709fe560f4a841f57ed2c665099c8091d38497835743f4c28d9c6f007186cc34a99f82a1022990fbd2eadab72ce091de846e1c6553544a7806b1192b9f6dd4d952c544f610c630f5e2e42d315ce30133f42999ad30903725fe012e5338dfdbd9ba83abbe3274b6a6461c8453e227e09ca := by decide +kernel
  have hden : bracketDen (focusAt (139 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xddedb55adf68589a4db627e5a18ac966a8f7d18be22879e29d65a9b0ed8fa7aee61ef4e7d3ff8e49673c2c0fd62492a3e361e48cb1247a20e7fe2b7cf08782b128a65f40e5530d99df3bb6d7af9b0f0654965af970994f470b7b9d8604f6afa17e5a693c90051af0bffaceded172121279c2173cb940582bbbe2a0161fa2f7b446d1d768df542b2476ccf7788597733ce314f125c467438a17b5b6d2135fa7c5aeb8d140a0bb0ebb54e8bc713b1b2eeff651fa0b520f9b5a47bb427c1f619c1411b4a71d4b54cad03dd1fe0fac4b9aaed1908ad21e3e9bbd8ddf82ade683595a5897ab5eb95a5b8aafbbd5fcb105b5badc1e30ee6c9a5cd0811d6b5e2d7421dd0b515c61d29e62ab4582fbdf53e8c095302e0717e81e401c46ddd3d1adddff883e654401b89324be2ef9fa7ad09c609986aa6408c2039a0791b239e538126c27b709fe560f4a841f57ed2c665099c8091d38497835743f4c28d9c6f007186cc34a99f82a1022990fbd2eadab72ce091de846e1c6553544a7806b1192b9f6dd4d952c544f610c630f5e2e42d315ce30133f42999ad30903725fe012e5338dfdbd9ba83abbe3274b6a6461c8453e227e09ca : ℤ) + 5 = 0xddedb55adf68589a4db627e5a18ac966a8f7d18be22879e29d65a9b0ed8fa7aee61ef4e7d3ff8e49673c2c0fd62492a3e361e48cb1247a20e7fe2b7cf08782b128a65f40e5530d99df3bb6d7af9b0f0654965af970994f470b7b9d8604f6afa17e5a693c90051af0bffaceded172121279c2173cb940582bbbe2a0161fa2f7b446d1d768df542b2476ccf7788597733ce314f125c467438a17b5b6d2135fa7c5aeb8d140a0bb0ebb54e8bc713b1b2eeff651fa0b520f9b5a47bb427c1f619c1411b4a71d4b54cad03dd1fe0fac4b9aaed1908ad21e3e9bbd8ddf82ade683595a5897ab5eb95a5b8aafbbd5fcb105b5badc1e30ee6c9a5cd0811d6b5e2d7421dd0b515c61d29e62ab4582fbdf53e8c095302e0717e81e401c46ddd3d1adddff883e654401b89324be2ef9fa7ad09c609986aa6408c2039a0791b239e538126c27b709fe560f4a841f57ed2c665099c8091d38497835743f4c28d9c6f007186cc34a99f82a1022990fbd2eadab72ce091de846e1c6553544a7806b1192b9f6dd4d952c544f610c630f5e2e42d315ce30133f42999ad30903725fe012e5338dfdbd9ba83abbe3274b6a6461c8453e227e09cf by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0140 :
    betaHardy (catalogLo (139 : Fin 1000)) * betaHardy (catalogHi (139 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
