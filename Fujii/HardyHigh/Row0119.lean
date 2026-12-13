import Fujii.HardyHigh.Row0119Part00
import Fujii.HardyHigh.Row0119Part01
import Fujii.HardyHigh.Row0119Part02
import Fujii.HardyHigh.Row0119Part03
import Fujii.HardyHigh.Row0119Part04
import Fujii.HardyHigh.Row0119Part05
import Fujii.HardyHigh.Row0119Part06
import Fujii.HardyHigh.Row0119Part07
import Fujii.HardyHigh.Row0119Part08
import Fujii.HardyHigh.Row0119Part09
import Fujii.HardyHigh.Row0119Part10
import Fujii.HardyHigh.Row0119Part11
import Fujii.HardyHigh.Row0119Part12
import Fujii.HardyHigh.Row0119Part13
import Fujii.HardyHigh.Row0119Part14
import Fujii.HardyHigh.Row0119Part15
import Fujii.HardyHigh.Row0119Part16
import Fujii.HardyHigh.Row0119Part17
import Fujii.HardyHigh.Row0119Part18
import Fujii.HardyHigh.Row0119Part19
import Fujii.HardyHigh.Row0119Part20
import Fujii.HardyHigh.Row0119Part21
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
  ⟨highNodesPart00, Row0119Part00.lo⟩,
  ⟨highNodesPart01, Row0119Part01.lo⟩,
  ⟨highNodesPart02, Row0119Part02.lo⟩,
  ⟨highNodesPart03, Row0119Part03.lo⟩,
  ⟨highNodesPart04, Row0119Part04.lo⟩,
  ⟨highNodesPart05, Row0119Part05.lo⟩,
  ⟨highNodesPart06, Row0119Part06.lo⟩,
  ⟨highNodesPart07, Row0119Part07.lo⟩,
  ⟨highNodesPart08, Row0119Part08.lo⟩,
  ⟨highNodesPart09, Row0119Part09.lo⟩,
  ⟨highNodesPart10, Row0119Part10.lo⟩,
  ⟨highNodesPart11, Row0119Part11.lo⟩,
  ⟨highNodesPart12, Row0119Part12.lo⟩,
  ⟨highNodesPart13, Row0119Part13.lo⟩,
  ⟨highNodesPart14, Row0119Part14.lo⟩,
  ⟨highNodesPart15, Row0119Part15.lo⟩,
  ⟨highNodesPart16, Row0119Part16.lo⟩,
  ⟨highNodesPart17, Row0119Part17.lo⟩,
  ⟨highNodesPart18, Row0119Part18.lo⟩,
  ⟨highNodesPart19, Row0119Part19.lo⟩,
  ⟨highNodesPart20, Row0119Part20.lo⟩,
  ⟨highNodesPart21, Row0119Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc23b5cb306988ecfe4a01881ac01350c97df9f1bf3507336de6e072dc691717926eb822b95955b7e17278c721e7db77bea7a3a51867c0448ba274821f480dbbcd325fc28b32ae27435f8a8ee65b6da9f0eae6432460a4e04726c145b5419d9b49dc6563ddbe120b77393a80f852bd12243c52879fc48b9d3a689fe8b16774dea0346a455b2f7b35f9915136e8a8341534bfcde33e4c78fb62d25f746b6a0efaae49f3f10f69d51fff1af8e8419ccd570227f6b003cf7de1987b7e2fc2b77dc9a6b635f83f10afe79e17f8dc8acff6c6eabcca2246bb4f5b79b7b17dba18644c6fc08c7284b41820aef6edcf85d23f19d77bd344660874b89655b4164ca8d0b828dc0912c3605cd76034e560f18a5dd39a3d06aa5eb2002c825d783e80c952e1cb1dbade357ff886d32c90c27f15aa73b78fc32d9f45e1de32ec4dc92525a2af37c448de1342260e2433e7749a1097e6fae2f56927aad3898114e26e12e8887141a579cb08a0aa16b94e1d2cb6a9f882d200ae1e035a6165a8fad3b2ddff9d3d61ae6ff8d74d29240dfd869787a92e7cd1d13b6ab41e2e65d9e9bc2981753d2d6dbeecb7e8e04b28c50fdb18ed9df3d3e33 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0119Part00.lo_sum,
    Row0119Part01.lo_sum,
    Row0119Part02.lo_sum,
    Row0119Part03.lo_sum,
    Row0119Part04.lo_sum,
    Row0119Part05.lo_sum,
    Row0119Part06.lo_sum,
    Row0119Part07.lo_sum,
    Row0119Part08.lo_sum,
    Row0119Part09.lo_sum,
    Row0119Part10.lo_sum,
    Row0119Part11.lo_sum,
    Row0119Part12.lo_sum,
    Row0119Part13.lo_sum,
    Row0119Part14.lo_sum,
    Row0119Part15.lo_sum,
    Row0119Part16.lo_sum,
    Row0119Part17.lo_sum,
    Row0119Part18.lo_sum,
    Row0119Part19.lo_sum,
    Row0119Part20.lo_sum,
    Row0119Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0119Part00.hi⟩,
  ⟨highNodesPart01, Row0119Part01.hi⟩,
  ⟨highNodesPart02, Row0119Part02.hi⟩,
  ⟨highNodesPart03, Row0119Part03.hi⟩,
  ⟨highNodesPart04, Row0119Part04.hi⟩,
  ⟨highNodesPart05, Row0119Part05.hi⟩,
  ⟨highNodesPart06, Row0119Part06.hi⟩,
  ⟨highNodesPart07, Row0119Part07.hi⟩,
  ⟨highNodesPart08, Row0119Part08.hi⟩,
  ⟨highNodesPart09, Row0119Part09.hi⟩,
  ⟨highNodesPart10, Row0119Part10.hi⟩,
  ⟨highNodesPart11, Row0119Part11.hi⟩,
  ⟨highNodesPart12, Row0119Part12.hi⟩,
  ⟨highNodesPart13, Row0119Part13.hi⟩,
  ⟨highNodesPart14, Row0119Part14.hi⟩,
  ⟨highNodesPart15, Row0119Part15.hi⟩,
  ⟨highNodesPart16, Row0119Part16.hi⟩,
  ⟨highNodesPart17, Row0119Part17.hi⟩,
  ⟨highNodesPart18, Row0119Part18.hi⟩,
  ⟨highNodesPart19, Row0119Part19.hi⟩,
  ⟨highNodesPart20, Row0119Part20.hi⟩,
  ⟨highNodesPart21, Row0119Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc23b5cb306988ecfe4a01881ac01350c97df9f1bf3507336de6e072dc691717926eb822b95955b7e17278c721e7db77bea7a3a51867c0448ba274821f480dbbcd325fc28b32ae27435f8a8ee65b6da9f0eae6432460a4e04726c145b5419d9b49dc6563ddbe120b77393a80f852bd12243c52879fc48b9d3a689fe8b16774dea0346a455b2f7b35f9915136e8a8341534bfcde33e4c78fb62d25f746b6a0efaae49f3f10f69d51fff1af8e8419ccd570227f6b003cf7de1987b7e2fc2b77dc9a6b635f83f10afe79e17f8dc8acff6c6eabcca2246bb4f5b79b7b17dba18644c6fc08c7284b41820aef6edcf85d23f19d77bd344660874b89655b4164ca8d0b828dc0912c3605cd76034e560f18a5dd39a3d06aa5eb2002c825d783e80c952e1cb1dbade357ff886d32c90c27f15aa73b78fc32d9f45e1de32ec4dc92525a2af37c448de1342260e2433e7749a1097e6fae2f56927aad3898114e26e12e8887141a579cb08a0aa16b94e1d2cb6a9f882d200ae1e035a6165a8fad3b2ddff9d3d61ae6ff8d74d29240dfd869787a92e7cd1d13b6ab41e2e65d9e9bc2981753d2d6dbeecb7e8e04b28c50fdb18ed9df3d3e38 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0119Part00.hi_sum,
    Row0119Part01.hi_sum,
    Row0119Part02.hi_sum,
    Row0119Part03.hi_sum,
    Row0119Part04.hi_sum,
    Row0119Part05.hi_sum,
    Row0119Part06.hi_sum,
    Row0119Part07.hi_sum,
    Row0119Part08.hi_sum,
    Row0119Part09.hi_sum,
    Row0119Part10.hi_sum,
    Row0119Part11.hi_sum,
    Row0119Part12.hi_sum,
    Row0119Part13.hi_sum,
    Row0119Part14.hi_sum,
    Row0119Part15.hi_sum,
    Row0119Part16.hi_sum,
    Row0119Part17.hi_sum,
    Row0119Part18.hi_sum,
    Row0119Part19.hi_sum,
    Row0119Part20.hi_sum,
    Row0119Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (118 : Fin 1000) = true := by
  have hlo : (rowAt (118 : Fin 1000).val).lo = 0xc23b5cb306988ecfe4a01881ac01350c97df9f1bf3507336de6e072dc691717926eb822b95955b7e17278c721e7db77bea7a3a51867c0448ba274821f480dbbcd325fc28b32ae27435f8a8ee65b6da9f0eae6432460a4e04726c145b5419d9b49dc6563ddbe120b77393a80f852bd12243c52879fc48b9d3a689fe8b16774dea0346a455b2f7b35f9915136e8a8341534bfcde33e4c78fb62d25f746b6a0efaae49f3f10f69d51fff1af8e8419ccd570227f6b003cf7de1987b7e2fc2b77dc9a6b635f83f10afe79e17f8dc8acff6c6eabcca2246bb4f5b79b7b17dba18644c6fc08c7284b41820aef6edcf85d23f19d77bd344660874b89655b4164ca8d0b828dc0912c3605cd76034e560f18a5dd39a3d06aa5eb2002c825d783e80c952e1cb1dbade357ff886d32c90c27f15aa73b78fc32d9f45e1de32ec4dc92525a2af37c448de1342260e2433e7749a1097e6fae2f56927aad3898114e26e12e8887141a579cb08a0aa16b94e1d2cb6a9f882d200ae1e035a6165a8fad3b2ddff9d3d61ae6ff8d74d29240dfd869787a92e7cd1d13b6ab41e2e65d9e9bc2981753d2d6dbeecb7e8e04b28c50fdb18ed9df3d3e33 := by decide +kernel
  have hden : bracketDen (focusAt (118 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc23b5cb306988ecfe4a01881ac01350c97df9f1bf3507336de6e072dc691717926eb822b95955b7e17278c721e7db77bea7a3a51867c0448ba274821f480dbbcd325fc28b32ae27435f8a8ee65b6da9f0eae6432460a4e04726c145b5419d9b49dc6563ddbe120b77393a80f852bd12243c52879fc48b9d3a689fe8b16774dea0346a455b2f7b35f9915136e8a8341534bfcde33e4c78fb62d25f746b6a0efaae49f3f10f69d51fff1af8e8419ccd570227f6b003cf7de1987b7e2fc2b77dc9a6b635f83f10afe79e17f8dc8acff6c6eabcca2246bb4f5b79b7b17dba18644c6fc08c7284b41820aef6edcf85d23f19d77bd344660874b89655b4164ca8d0b828dc0912c3605cd76034e560f18a5dd39a3d06aa5eb2002c825d783e80c952e1cb1dbade357ff886d32c90c27f15aa73b78fc32d9f45e1de32ec4dc92525a2af37c448de1342260e2433e7749a1097e6fae2f56927aad3898114e26e12e8887141a579cb08a0aa16b94e1d2cb6a9f882d200ae1e035a6165a8fad3b2ddff9d3d61ae6ff8d74d29240dfd869787a92e7cd1d13b6ab41e2e65d9e9bc2981753d2d6dbeecb7e8e04b28c50fdb18ed9df3d3e33 : ℤ) + 5 = 0xc23b5cb306988ecfe4a01881ac01350c97df9f1bf3507336de6e072dc691717926eb822b95955b7e17278c721e7db77bea7a3a51867c0448ba274821f480dbbcd325fc28b32ae27435f8a8ee65b6da9f0eae6432460a4e04726c145b5419d9b49dc6563ddbe120b77393a80f852bd12243c52879fc48b9d3a689fe8b16774dea0346a455b2f7b35f9915136e8a8341534bfcde33e4c78fb62d25f746b6a0efaae49f3f10f69d51fff1af8e8419ccd570227f6b003cf7de1987b7e2fc2b77dc9a6b635f83f10afe79e17f8dc8acff6c6eabcca2246bb4f5b79b7b17dba18644c6fc08c7284b41820aef6edcf85d23f19d77bd344660874b89655b4164ca8d0b828dc0912c3605cd76034e560f18a5dd39a3d06aa5eb2002c825d783e80c952e1cb1dbade357ff886d32c90c27f15aa73b78fc32d9f45e1de32ec4dc92525a2af37c448de1342260e2433e7749a1097e6fae2f56927aad3898114e26e12e8887141a579cb08a0aa16b94e1d2cb6a9f882d200ae1e035a6165a8fad3b2ddff9d3d61ae6ff8d74d29240dfd869787a92e7cd1d13b6ab41e2e65d9e9bc2981753d2d6dbeecb7e8e04b28c50fdb18ed9df3d3e38 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0119 :
    betaHardy (catalogLo (118 : Fin 1000)) * betaHardy (catalogHi (118 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
