import Fujii.HardyHigh.Row0138Part00
import Fujii.HardyHigh.Row0138Part01
import Fujii.HardyHigh.Row0138Part02
import Fujii.HardyHigh.Row0138Part03
import Fujii.HardyHigh.Row0138Part04
import Fujii.HardyHigh.Row0138Part05
import Fujii.HardyHigh.Row0138Part06
import Fujii.HardyHigh.Row0138Part07
import Fujii.HardyHigh.Row0138Part08
import Fujii.HardyHigh.Row0138Part09
import Fujii.HardyHigh.Row0138Part10
import Fujii.HardyHigh.Row0138Part11
import Fujii.HardyHigh.Row0138Part12
import Fujii.HardyHigh.Row0138Part13
import Fujii.HardyHigh.Row0138Part14
import Fujii.HardyHigh.Row0138Part15
import Fujii.HardyHigh.Row0138Part16
import Fujii.HardyHigh.Row0138Part17
import Fujii.HardyHigh.Row0138Part18
import Fujii.HardyHigh.Row0138Part19
import Fujii.HardyHigh.Row0138Part20
import Fujii.HardyHigh.Row0138Part21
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
  ⟨highNodesPart00, Row0138Part00.lo⟩,
  ⟨highNodesPart01, Row0138Part01.lo⟩,
  ⟨highNodesPart02, Row0138Part02.lo⟩,
  ⟨highNodesPart03, Row0138Part03.lo⟩,
  ⟨highNodesPart04, Row0138Part04.lo⟩,
  ⟨highNodesPart05, Row0138Part05.lo⟩,
  ⟨highNodesPart06, Row0138Part06.lo⟩,
  ⟨highNodesPart07, Row0138Part07.lo⟩,
  ⟨highNodesPart08, Row0138Part08.lo⟩,
  ⟨highNodesPart09, Row0138Part09.lo⟩,
  ⟨highNodesPart10, Row0138Part10.lo⟩,
  ⟨highNodesPart11, Row0138Part11.lo⟩,
  ⟨highNodesPart12, Row0138Part12.lo⟩,
  ⟨highNodesPart13, Row0138Part13.lo⟩,
  ⟨highNodesPart14, Row0138Part14.lo⟩,
  ⟨highNodesPart15, Row0138Part15.lo⟩,
  ⟨highNodesPart16, Row0138Part16.lo⟩,
  ⟨highNodesPart17, Row0138Part17.lo⟩,
  ⟨highNodesPart18, Row0138Part18.lo⟩,
  ⟨highNodesPart19, Row0138Part19.lo⟩,
  ⟨highNodesPart20, Row0138Part20.lo⟩,
  ⟨highNodesPart21, Row0138Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xdb2c34236602028479b38a3430f281804d573b7b157ca32f239c0db95174355fb892a16fc3f024aea8291a1f2a7c9b8b027c9adf5425a2fcce664cddb5e2fe6b17f941ca4bcfac89f45d68a9757aea4281df22643200def794633957f71142e1158e3612188256a7c4ca14abc9f753038841961c33ca9fcd40896ffa3d2243791b09ecbb6ab4b8b13c6607dae22893fca33f22bc797562a68be91a8fd2fd9fd164b0377f2a0a3563873ac035b6ea1af7f7b8b0453e6651223e387ad1e13379597f243f908debc2603d853c489e317abc6a0c321c84bcbb3a6a068777e45c0082d1c5bbd9e4f8c823fab3fadce934c58ef3ca3ba0905a677e39d00c5b02aaa89f26ff216e8f03841c865e2f75a16d560b548031c57f7cee86e605818169103d9a534fed558970bef0065d1a2f19b37f7271f0f5d93b9aba14b693b5e5eca964fd082ff4b86b59824bbb843c6f5f19abd519951211cf2ce4091e9f9cc93ce62480e43ed0f7e67b66a70ea34b90c87858203b87307c449ba78ec19fe17c20a29d4acb89bf5da25e76c3af0d1fc05c9c935b012cb1bd9f2432b9ce302ab9ea4420b0be6f039d64a4bce90568a4bf7ca7bf7807 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0138Part00.lo_sum,
    Row0138Part01.lo_sum,
    Row0138Part02.lo_sum,
    Row0138Part03.lo_sum,
    Row0138Part04.lo_sum,
    Row0138Part05.lo_sum,
    Row0138Part06.lo_sum,
    Row0138Part07.lo_sum,
    Row0138Part08.lo_sum,
    Row0138Part09.lo_sum,
    Row0138Part10.lo_sum,
    Row0138Part11.lo_sum,
    Row0138Part12.lo_sum,
    Row0138Part13.lo_sum,
    Row0138Part14.lo_sum,
    Row0138Part15.lo_sum,
    Row0138Part16.lo_sum,
    Row0138Part17.lo_sum,
    Row0138Part18.lo_sum,
    Row0138Part19.lo_sum,
    Row0138Part20.lo_sum,
    Row0138Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0138Part00.hi⟩,
  ⟨highNodesPart01, Row0138Part01.hi⟩,
  ⟨highNodesPart02, Row0138Part02.hi⟩,
  ⟨highNodesPart03, Row0138Part03.hi⟩,
  ⟨highNodesPart04, Row0138Part04.hi⟩,
  ⟨highNodesPart05, Row0138Part05.hi⟩,
  ⟨highNodesPart06, Row0138Part06.hi⟩,
  ⟨highNodesPart07, Row0138Part07.hi⟩,
  ⟨highNodesPart08, Row0138Part08.hi⟩,
  ⟨highNodesPart09, Row0138Part09.hi⟩,
  ⟨highNodesPart10, Row0138Part10.hi⟩,
  ⟨highNodesPart11, Row0138Part11.hi⟩,
  ⟨highNodesPart12, Row0138Part12.hi⟩,
  ⟨highNodesPart13, Row0138Part13.hi⟩,
  ⟨highNodesPart14, Row0138Part14.hi⟩,
  ⟨highNodesPart15, Row0138Part15.hi⟩,
  ⟨highNodesPart16, Row0138Part16.hi⟩,
  ⟨highNodesPart17, Row0138Part17.hi⟩,
  ⟨highNodesPart18, Row0138Part18.hi⟩,
  ⟨highNodesPart19, Row0138Part19.hi⟩,
  ⟨highNodesPart20, Row0138Part20.hi⟩,
  ⟨highNodesPart21, Row0138Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xdb2c34236602028479b38a3430f281804d573b7b157ca32f239c0db95174355fb892a16fc3f024aea8291a1f2a7c9b8b027c9adf5425a2fcce664cddb5e2fe6b17f941ca4bcfac89f45d68a9757aea4281df22643200def794633957f71142e1158e3612188256a7c4ca14abc9f753038841961c33ca9fcd40896ffa3d2243791b09ecbb6ab4b8b13c6607dae22893fca33f22bc797562a68be91a8fd2fd9fd164b0377f2a0a3563873ac035b6ea1af7f7b8b0453e6651223e387ad1e13379597f243f908debc2603d853c489e317abc6a0c321c84bcbb3a6a068777e45c0082d1c5bbd9e4f8c823fab3fadce934c58ef3ca3ba0905a677e39d00c5b02aaa89f26ff216e8f03841c865e2f75a16d560b548031c57f7cee86e605818169103d9a534fed558970bef0065d1a2f19b37f7271f0f5d93b9aba14b693b5e5eca964fd082ff4b86b59824bbb843c6f5f19abd519951211cf2ce4091e9f9cc93ce62480e43ed0f7e67b66a70ea34b90c87858203b87307c449ba78ec19fe17c20a29d4acb89bf5da25e76c3af0d1fc05c9c935b012cb1bd9f2432b9ce302ab9ea4420b0be6f039d64a4bce90568a4bf7ca7bf780c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0138Part00.hi_sum,
    Row0138Part01.hi_sum,
    Row0138Part02.hi_sum,
    Row0138Part03.hi_sum,
    Row0138Part04.hi_sum,
    Row0138Part05.hi_sum,
    Row0138Part06.hi_sum,
    Row0138Part07.hi_sum,
    Row0138Part08.hi_sum,
    Row0138Part09.hi_sum,
    Row0138Part10.hi_sum,
    Row0138Part11.hi_sum,
    Row0138Part12.hi_sum,
    Row0138Part13.hi_sum,
    Row0138Part14.hi_sum,
    Row0138Part15.hi_sum,
    Row0138Part16.hi_sum,
    Row0138Part17.hi_sum,
    Row0138Part18.hi_sum,
    Row0138Part19.hi_sum,
    Row0138Part20.hi_sum,
    Row0138Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (137 : Fin 1000) = true := by
  have hlo : (rowAt (137 : Fin 1000).val).lo = 0xdb2c34236602028479b38a3430f281804d573b7b157ca32f239c0db95174355fb892a16fc3f024aea8291a1f2a7c9b8b027c9adf5425a2fcce664cddb5e2fe6b17f941ca4bcfac89f45d68a9757aea4281df22643200def794633957f71142e1158e3612188256a7c4ca14abc9f753038841961c33ca9fcd40896ffa3d2243791b09ecbb6ab4b8b13c6607dae22893fca33f22bc797562a68be91a8fd2fd9fd164b0377f2a0a3563873ac035b6ea1af7f7b8b0453e6651223e387ad1e13379597f243f908debc2603d853c489e317abc6a0c321c84bcbb3a6a068777e45c0082d1c5bbd9e4f8c823fab3fadce934c58ef3ca3ba0905a677e39d00c5b02aaa89f26ff216e8f03841c865e2f75a16d560b548031c57f7cee86e605818169103d9a534fed558970bef0065d1a2f19b37f7271f0f5d93b9aba14b693b5e5eca964fd082ff4b86b59824bbb843c6f5f19abd519951211cf2ce4091e9f9cc93ce62480e43ed0f7e67b66a70ea34b90c87858203b87307c449ba78ec19fe17c20a29d4acb89bf5da25e76c3af0d1fc05c9c935b012cb1bd9f2432b9ce302ab9ea4420b0be6f039d64a4bce90568a4bf7ca7bf7807 := by decide +kernel
  have hden : bracketDen (focusAt (137 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xdb2c34236602028479b38a3430f281804d573b7b157ca32f239c0db95174355fb892a16fc3f024aea8291a1f2a7c9b8b027c9adf5425a2fcce664cddb5e2fe6b17f941ca4bcfac89f45d68a9757aea4281df22643200def794633957f71142e1158e3612188256a7c4ca14abc9f753038841961c33ca9fcd40896ffa3d2243791b09ecbb6ab4b8b13c6607dae22893fca33f22bc797562a68be91a8fd2fd9fd164b0377f2a0a3563873ac035b6ea1af7f7b8b0453e6651223e387ad1e13379597f243f908debc2603d853c489e317abc6a0c321c84bcbb3a6a068777e45c0082d1c5bbd9e4f8c823fab3fadce934c58ef3ca3ba0905a677e39d00c5b02aaa89f26ff216e8f03841c865e2f75a16d560b548031c57f7cee86e605818169103d9a534fed558970bef0065d1a2f19b37f7271f0f5d93b9aba14b693b5e5eca964fd082ff4b86b59824bbb843c6f5f19abd519951211cf2ce4091e9f9cc93ce62480e43ed0f7e67b66a70ea34b90c87858203b87307c449ba78ec19fe17c20a29d4acb89bf5da25e76c3af0d1fc05c9c935b012cb1bd9f2432b9ce302ab9ea4420b0be6f039d64a4bce90568a4bf7ca7bf7807 : ℤ) + 5 = 0xdb2c34236602028479b38a3430f281804d573b7b157ca32f239c0db95174355fb892a16fc3f024aea8291a1f2a7c9b8b027c9adf5425a2fcce664cddb5e2fe6b17f941ca4bcfac89f45d68a9757aea4281df22643200def794633957f71142e1158e3612188256a7c4ca14abc9f753038841961c33ca9fcd40896ffa3d2243791b09ecbb6ab4b8b13c6607dae22893fca33f22bc797562a68be91a8fd2fd9fd164b0377f2a0a3563873ac035b6ea1af7f7b8b0453e6651223e387ad1e13379597f243f908debc2603d853c489e317abc6a0c321c84bcbb3a6a068777e45c0082d1c5bbd9e4f8c823fab3fadce934c58ef3ca3ba0905a677e39d00c5b02aaa89f26ff216e8f03841c865e2f75a16d560b548031c57f7cee86e605818169103d9a534fed558970bef0065d1a2f19b37f7271f0f5d93b9aba14b693b5e5eca964fd082ff4b86b59824bbb843c6f5f19abd519951211cf2ce4091e9f9cc93ce62480e43ed0f7e67b66a70ea34b90c87858203b87307c449ba78ec19fe17c20a29d4acb89bf5da25e76c3af0d1fc05c9c935b012cb1bd9f2432b9ce302ab9ea4420b0be6f039d64a4bce90568a4bf7ca7bf780c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0138 :
    betaHardy (catalogLo (137 : Fin 1000)) * betaHardy (catalogHi (137 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
