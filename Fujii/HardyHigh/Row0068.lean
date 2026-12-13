import Fujii.HardyHigh.Row0068Part00
import Fujii.HardyHigh.Row0068Part01
import Fujii.HardyHigh.Row0068Part02
import Fujii.HardyHigh.Row0068Part03
import Fujii.HardyHigh.Row0068Part04
import Fujii.HardyHigh.Row0068Part05
import Fujii.HardyHigh.Row0068Part06
import Fujii.HardyHigh.Row0068Part07
import Fujii.HardyHigh.Row0068Part08
import Fujii.HardyHigh.Row0068Part09
import Fujii.HardyHigh.Row0068Part10
import Fujii.HardyHigh.Row0068Part11
import Fujii.HardyHigh.Row0068Part12
import Fujii.HardyHigh.Row0068Part13
import Fujii.HardyHigh.Row0068Part14
import Fujii.HardyHigh.Row0068Part15
import Fujii.HardyHigh.Row0068Part16
import Fujii.HardyHigh.Row0068Part17
import Fujii.HardyHigh.Row0068Part18
import Fujii.HardyHigh.Row0068Part19
import Fujii.HardyHigh.Row0068Part20
import Fujii.HardyHigh.Row0068Part21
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
  ⟨highNodesPart00, Row0068Part00.lo⟩,
  ⟨highNodesPart01, Row0068Part01.lo⟩,
  ⟨highNodesPart02, Row0068Part02.lo⟩,
  ⟨highNodesPart03, Row0068Part03.lo⟩,
  ⟨highNodesPart04, Row0068Part04.lo⟩,
  ⟨highNodesPart05, Row0068Part05.lo⟩,
  ⟨highNodesPart06, Row0068Part06.lo⟩,
  ⟨highNodesPart07, Row0068Part07.lo⟩,
  ⟨highNodesPart08, Row0068Part08.lo⟩,
  ⟨highNodesPart09, Row0068Part09.lo⟩,
  ⟨highNodesPart10, Row0068Part10.lo⟩,
  ⟨highNodesPart11, Row0068Part11.lo⟩,
  ⟨highNodesPart12, Row0068Part12.lo⟩,
  ⟨highNodesPart13, Row0068Part13.lo⟩,
  ⟨highNodesPart14, Row0068Part14.lo⟩,
  ⟨highNodesPart15, Row0068Part15.lo⟩,
  ⟨highNodesPart16, Row0068Part16.lo⟩,
  ⟨highNodesPart17, Row0068Part17.lo⟩,
  ⟨highNodesPart18, Row0068Part18.lo⟩,
  ⟨highNodesPart19, Row0068Part19.lo⟩,
  ⟨highNodesPart20, Row0068Part20.lo⟩,
  ⟨highNodesPart21, Row0068Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x7dc4bdb2a82c7d5a4a459e3b70ae905102eb74502aa2d98aeb84c195df44068e18c2b092bbee0dc2ff148c08fc80bae092b4318b616dc8e723e3110be1d1c9829554f49ebb34f426648d19e6e06b5c0c1c9b12efc6ef4dbb4685698e7bbc6a6b8112734f5e6d72d9a44d5e2ceaf01b963ebceb8f28c579a9c85b96026aed2d7f33cc8c370e0d756c46a62b655bc0c662aedb31ef6f8589683d7cb50c406b64dcf1f310a519118d53dcc06c8edfde0b012c76c06c15c830b1bf570f8e710671d10bfcce44377c461b647519e30db6f578ccbb0cca8bc53a2b71e7e7eca0bfdc414cfc8bc9811e492fd6a18836ca1a9ab18cdc4125cccf8ddd470e3955e7512c12bf35de3d9e96691d41556ee198b9bea85b96095bb935bc075cb43f32cf5ef713580e2edb33ba0efb8f93a448cebd3f8b19978388dfeb0504bc8d66f0487328efb08dbab73bb5558914b41c23a0ce95013375cd41a5c487e489d011f3f33319083e98d109a459de9396ce5bb4ec6c85c7dcbb06fa6e14ce298bb1a4fb581d6d280821f3761d2e50faacafb4039f550ed6b9763752bb4c39a28b515378db7658805d0618e996e1604f3eb55e98d59884dd67 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0068Part00.lo_sum,
    Row0068Part01.lo_sum,
    Row0068Part02.lo_sum,
    Row0068Part03.lo_sum,
    Row0068Part04.lo_sum,
    Row0068Part05.lo_sum,
    Row0068Part06.lo_sum,
    Row0068Part07.lo_sum,
    Row0068Part08.lo_sum,
    Row0068Part09.lo_sum,
    Row0068Part10.lo_sum,
    Row0068Part11.lo_sum,
    Row0068Part12.lo_sum,
    Row0068Part13.lo_sum,
    Row0068Part14.lo_sum,
    Row0068Part15.lo_sum,
    Row0068Part16.lo_sum,
    Row0068Part17.lo_sum,
    Row0068Part18.lo_sum,
    Row0068Part19.lo_sum,
    Row0068Part20.lo_sum,
    Row0068Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0068Part00.hi⟩,
  ⟨highNodesPart01, Row0068Part01.hi⟩,
  ⟨highNodesPart02, Row0068Part02.hi⟩,
  ⟨highNodesPart03, Row0068Part03.hi⟩,
  ⟨highNodesPart04, Row0068Part04.hi⟩,
  ⟨highNodesPart05, Row0068Part05.hi⟩,
  ⟨highNodesPart06, Row0068Part06.hi⟩,
  ⟨highNodesPart07, Row0068Part07.hi⟩,
  ⟨highNodesPart08, Row0068Part08.hi⟩,
  ⟨highNodesPart09, Row0068Part09.hi⟩,
  ⟨highNodesPart10, Row0068Part10.hi⟩,
  ⟨highNodesPart11, Row0068Part11.hi⟩,
  ⟨highNodesPart12, Row0068Part12.hi⟩,
  ⟨highNodesPart13, Row0068Part13.hi⟩,
  ⟨highNodesPart14, Row0068Part14.hi⟩,
  ⟨highNodesPart15, Row0068Part15.hi⟩,
  ⟨highNodesPart16, Row0068Part16.hi⟩,
  ⟨highNodesPart17, Row0068Part17.hi⟩,
  ⟨highNodesPart18, Row0068Part18.hi⟩,
  ⟨highNodesPart19, Row0068Part19.hi⟩,
  ⟨highNodesPart20, Row0068Part20.hi⟩,
  ⟨highNodesPart21, Row0068Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x7dc4bdb2a82c7d5a4a459e3b70ae905102eb74502aa2d98aeb84c195df44068e18c2b092bbee0dc2ff148c08fc80bae092b4318b616dc8e723e3110be1d1c9829554f49ebb34f426648d19e6e06b5c0c1c9b12efc6ef4dbb4685698e7bbc6a6b8112734f5e6d72d9a44d5e2ceaf01b963ebceb8f28c579a9c85b96026aed2d7f33cc8c370e0d756c46a62b655bc0c662aedb31ef6f8589683d7cb50c406b64dcf1f310a519118d53dcc06c8edfde0b012c76c06c15c830b1bf570f8e710671d10bfcce44377c461b647519e30db6f578ccbb0cca8bc53a2b71e7e7eca0bfdc414cfc8bc9811e492fd6a18836ca1a9ab18cdc4125cccf8ddd470e3955e7512c12bf35de3d9e96691d41556ee198b9bea85b96095bb935bc075cb43f32cf5ef713580e2edb33ba0efb8f93a448cebd3f8b19978388dfeb0504bc8d66f0487328efb08dbab73bb5558914b41c23a0ce95013375cd41a5c487e489d011f3f33319083e98d109a459de9396ce5bb4ec6c85c7dcbb06fa6e14ce298bb1a4fb581d6d280821f3761d2e50faacafb4039f550ed6b9763752bb4c39a28b515378db7658805d0618e996e1604f3eb55e98d59884dd6c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0068Part00.hi_sum,
    Row0068Part01.hi_sum,
    Row0068Part02.hi_sum,
    Row0068Part03.hi_sum,
    Row0068Part04.hi_sum,
    Row0068Part05.hi_sum,
    Row0068Part06.hi_sum,
    Row0068Part07.hi_sum,
    Row0068Part08.hi_sum,
    Row0068Part09.hi_sum,
    Row0068Part10.hi_sum,
    Row0068Part11.hi_sum,
    Row0068Part12.hi_sum,
    Row0068Part13.hi_sum,
    Row0068Part14.hi_sum,
    Row0068Part15.hi_sum,
    Row0068Part16.hi_sum,
    Row0068Part17.hi_sum,
    Row0068Part18.hi_sum,
    Row0068Part19.hi_sum,
    Row0068Part20.hi_sum,
    Row0068Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (67 : Fin 1000) = true := by
  have hlo : (rowAt (67 : Fin 1000).val).lo = 0x7dc4bdb2a82c7d5a4a459e3b70ae905102eb74502aa2d98aeb84c195df44068e18c2b092bbee0dc2ff148c08fc80bae092b4318b616dc8e723e3110be1d1c9829554f49ebb34f426648d19e6e06b5c0c1c9b12efc6ef4dbb4685698e7bbc6a6b8112734f5e6d72d9a44d5e2ceaf01b963ebceb8f28c579a9c85b96026aed2d7f33cc8c370e0d756c46a62b655bc0c662aedb31ef6f8589683d7cb50c406b64dcf1f310a519118d53dcc06c8edfde0b012c76c06c15c830b1bf570f8e710671d10bfcce44377c461b647519e30db6f578ccbb0cca8bc53a2b71e7e7eca0bfdc414cfc8bc9811e492fd6a18836ca1a9ab18cdc4125cccf8ddd470e3955e7512c12bf35de3d9e96691d41556ee198b9bea85b96095bb935bc075cb43f32cf5ef713580e2edb33ba0efb8f93a448cebd3f8b19978388dfeb0504bc8d66f0487328efb08dbab73bb5558914b41c23a0ce95013375cd41a5c487e489d011f3f33319083e98d109a459de9396ce5bb4ec6c85c7dcbb06fa6e14ce298bb1a4fb581d6d280821f3761d2e50faacafb4039f550ed6b9763752bb4c39a28b515378db7658805d0618e996e1604f3eb55e98d59884dd67 := by decide +kernel
  have hden : bracketDen (focusAt (67 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x7dc4bdb2a82c7d5a4a459e3b70ae905102eb74502aa2d98aeb84c195df44068e18c2b092bbee0dc2ff148c08fc80bae092b4318b616dc8e723e3110be1d1c9829554f49ebb34f426648d19e6e06b5c0c1c9b12efc6ef4dbb4685698e7bbc6a6b8112734f5e6d72d9a44d5e2ceaf01b963ebceb8f28c579a9c85b96026aed2d7f33cc8c370e0d756c46a62b655bc0c662aedb31ef6f8589683d7cb50c406b64dcf1f310a519118d53dcc06c8edfde0b012c76c06c15c830b1bf570f8e710671d10bfcce44377c461b647519e30db6f578ccbb0cca8bc53a2b71e7e7eca0bfdc414cfc8bc9811e492fd6a18836ca1a9ab18cdc4125cccf8ddd470e3955e7512c12bf35de3d9e96691d41556ee198b9bea85b96095bb935bc075cb43f32cf5ef713580e2edb33ba0efb8f93a448cebd3f8b19978388dfeb0504bc8d66f0487328efb08dbab73bb5558914b41c23a0ce95013375cd41a5c487e489d011f3f33319083e98d109a459de9396ce5bb4ec6c85c7dcbb06fa6e14ce298bb1a4fb581d6d280821f3761d2e50faacafb4039f550ed6b9763752bb4c39a28b515378db7658805d0618e996e1604f3eb55e98d59884dd67 : ℤ) + 5 = 0x7dc4bdb2a82c7d5a4a459e3b70ae905102eb74502aa2d98aeb84c195df44068e18c2b092bbee0dc2ff148c08fc80bae092b4318b616dc8e723e3110be1d1c9829554f49ebb34f426648d19e6e06b5c0c1c9b12efc6ef4dbb4685698e7bbc6a6b8112734f5e6d72d9a44d5e2ceaf01b963ebceb8f28c579a9c85b96026aed2d7f33cc8c370e0d756c46a62b655bc0c662aedb31ef6f8589683d7cb50c406b64dcf1f310a519118d53dcc06c8edfde0b012c76c06c15c830b1bf570f8e710671d10bfcce44377c461b647519e30db6f578ccbb0cca8bc53a2b71e7e7eca0bfdc414cfc8bc9811e492fd6a18836ca1a9ab18cdc4125cccf8ddd470e3955e7512c12bf35de3d9e96691d41556ee198b9bea85b96095bb935bc075cb43f32cf5ef713580e2edb33ba0efb8f93a448cebd3f8b19978388dfeb0504bc8d66f0487328efb08dbab73bb5558914b41c23a0ce95013375cd41a5c487e489d011f3f33319083e98d109a459de9396ce5bb4ec6c85c7dcbb06fa6e14ce298bb1a4fb581d6d280821f3761d2e50faacafb4039f550ed6b9763752bb4c39a28b515378db7658805d0618e996e1604f3eb55e98d59884dd6c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0068 :
    betaHardy (catalogLo (67 : Fin 1000)) * betaHardy (catalogHi (67 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
