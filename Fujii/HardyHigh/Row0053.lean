import Fujii.HardyHigh.Row0053Part00
import Fujii.HardyHigh.Row0053Part01
import Fujii.HardyHigh.Row0053Part02
import Fujii.HardyHigh.Row0053Part03
import Fujii.HardyHigh.Row0053Part04
import Fujii.HardyHigh.Row0053Part05
import Fujii.HardyHigh.Row0053Part06
import Fujii.HardyHigh.Row0053Part07
import Fujii.HardyHigh.Row0053Part08
import Fujii.HardyHigh.Row0053Part09
import Fujii.HardyHigh.Row0053Part10
import Fujii.HardyHigh.Row0053Part11
import Fujii.HardyHigh.Row0053Part12
import Fujii.HardyHigh.Row0053Part13
import Fujii.HardyHigh.Row0053Part14
import Fujii.HardyHigh.Row0053Part15
import Fujii.HardyHigh.Row0053Part16
import Fujii.HardyHigh.Row0053Part17
import Fujii.HardyHigh.Row0053Part18
import Fujii.HardyHigh.Row0053Part19
import Fujii.HardyHigh.Row0053Part20
import Fujii.HardyHigh.Row0053Part21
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
  ⟨highNodesPart00, Row0053Part00.lo⟩,
  ⟨highNodesPart01, Row0053Part01.lo⟩,
  ⟨highNodesPart02, Row0053Part02.lo⟩,
  ⟨highNodesPart03, Row0053Part03.lo⟩,
  ⟨highNodesPart04, Row0053Part04.lo⟩,
  ⟨highNodesPart05, Row0053Part05.lo⟩,
  ⟨highNodesPart06, Row0053Part06.lo⟩,
  ⟨highNodesPart07, Row0053Part07.lo⟩,
  ⟨highNodesPart08, Row0053Part08.lo⟩,
  ⟨highNodesPart09, Row0053Part09.lo⟩,
  ⟨highNodesPart10, Row0053Part10.lo⟩,
  ⟨highNodesPart11, Row0053Part11.lo⟩,
  ⟨highNodesPart12, Row0053Part12.lo⟩,
  ⟨highNodesPart13, Row0053Part13.lo⟩,
  ⟨highNodesPart14, Row0053Part14.lo⟩,
  ⟨highNodesPart15, Row0053Part15.lo⟩,
  ⟨highNodesPart16, Row0053Part16.lo⟩,
  ⟨highNodesPart17, Row0053Part17.lo⟩,
  ⟨highNodesPart18, Row0053Part18.lo⟩,
  ⟨highNodesPart19, Row0053Part19.lo⟩,
  ⟨highNodesPart20, Row0053Part20.lo⟩,
  ⟨highNodesPart21, Row0053Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6749bf4ee718129fa2c4a05b53011ccf9c90c9de804531856e7bdcf7d38e7735e8532c941d20465bbacf7965ac87cfd3d8520a35b6df8276537f36c1d3c946728064e4c36231be640c820bc772e926e03be11491d7c97245380865b4918f878d8b310b9650e5d9f32b28f8fa9754aa38fb288015f38819de78710b0d9c9e1711bae4fd03c31fb77146c4d7d7796b92984abac2af6d5ff8894310bad068d8c0d53b96fa737f7a41b7c996b966452aad7a7ce5c46dc428f48af23eba18c64a8ddf02a279f5a007cf0dc5606912483d447451598f9eb3de5202bff024f98371e2a5a9aa1e17ad89b2d51fa39995e9a8b69c19798480ade5e06508612674bf965f927d422a660411618ca65128cfa1f296cea08fbe54403d6a8f58021483e950f295f8edc8e88aebb9a915432d16ea8276e52e4da1c73941ed2514d248a34f54609b2970b3e6ad485f786eb6c44e5b52fdaf7b062549121f7ab1073b7d06ae9f0171c5d0343b91f509f573a71d92f1d55af2bcd9a4cedac811207cf475fc23f1afb607bc9181e6fa25a971aa0b590a92b1a6df549acc064495fd6f265f1499e493440147e6d53535dcb59bf785043238fb2577 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0053Part00.lo_sum,
    Row0053Part01.lo_sum,
    Row0053Part02.lo_sum,
    Row0053Part03.lo_sum,
    Row0053Part04.lo_sum,
    Row0053Part05.lo_sum,
    Row0053Part06.lo_sum,
    Row0053Part07.lo_sum,
    Row0053Part08.lo_sum,
    Row0053Part09.lo_sum,
    Row0053Part10.lo_sum,
    Row0053Part11.lo_sum,
    Row0053Part12.lo_sum,
    Row0053Part13.lo_sum,
    Row0053Part14.lo_sum,
    Row0053Part15.lo_sum,
    Row0053Part16.lo_sum,
    Row0053Part17.lo_sum,
    Row0053Part18.lo_sum,
    Row0053Part19.lo_sum,
    Row0053Part20.lo_sum,
    Row0053Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0053Part00.hi⟩,
  ⟨highNodesPart01, Row0053Part01.hi⟩,
  ⟨highNodesPart02, Row0053Part02.hi⟩,
  ⟨highNodesPart03, Row0053Part03.hi⟩,
  ⟨highNodesPart04, Row0053Part04.hi⟩,
  ⟨highNodesPart05, Row0053Part05.hi⟩,
  ⟨highNodesPart06, Row0053Part06.hi⟩,
  ⟨highNodesPart07, Row0053Part07.hi⟩,
  ⟨highNodesPart08, Row0053Part08.hi⟩,
  ⟨highNodesPart09, Row0053Part09.hi⟩,
  ⟨highNodesPart10, Row0053Part10.hi⟩,
  ⟨highNodesPart11, Row0053Part11.hi⟩,
  ⟨highNodesPart12, Row0053Part12.hi⟩,
  ⟨highNodesPart13, Row0053Part13.hi⟩,
  ⟨highNodesPart14, Row0053Part14.hi⟩,
  ⟨highNodesPart15, Row0053Part15.hi⟩,
  ⟨highNodesPart16, Row0053Part16.hi⟩,
  ⟨highNodesPart17, Row0053Part17.hi⟩,
  ⟨highNodesPart18, Row0053Part18.hi⟩,
  ⟨highNodesPart19, Row0053Part19.hi⟩,
  ⟨highNodesPart20, Row0053Part20.hi⟩,
  ⟨highNodesPart21, Row0053Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6749bf4ee718129fa2c4a05b53011ccf9c90c9de804531856e7bdcf7d38e7735e8532c941d20465bbacf7965ac87cfd3d8520a35b6df8276537f36c1d3c946728064e4c36231be640c820bc772e926e03be11491d7c97245380865b4918f878d8b310b9650e5d9f32b28f8fa9754aa38fb288015f38819de78710b0d9c9e1711bae4fd03c31fb77146c4d7d7796b92984abac2af6d5ff8894310bad068d8c0d53b96fa737f7a41b7c996b966452aad7a7ce5c46dc428f48af23eba18c64a8ddf02a279f5a007cf0dc5606912483d447451598f9eb3de5202bff024f98371e2a5a9aa1e17ad89b2d51fa39995e9a8b69c19798480ade5e06508612674bf965f927d422a660411618ca65128cfa1f296cea08fbe54403d6a8f58021483e950f295f8edc8e88aebb9a915432d16ea8276e52e4da1c73941ed2514d248a34f54609b2970b3e6ad485f786eb6c44e5b52fdaf7b062549121f7ab1073b7d06ae9f0171c5d0343b91f509f573a71d92f1d55af2bcd9a4cedac811207cf475fc23f1afb607bc9181e6fa25a971aa0b590a92b1a6df549acc064495fd6f265f1499e493440147e6d53535dcb59bf785043238fb257c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0053Part00.hi_sum,
    Row0053Part01.hi_sum,
    Row0053Part02.hi_sum,
    Row0053Part03.hi_sum,
    Row0053Part04.hi_sum,
    Row0053Part05.hi_sum,
    Row0053Part06.hi_sum,
    Row0053Part07.hi_sum,
    Row0053Part08.hi_sum,
    Row0053Part09.hi_sum,
    Row0053Part10.hi_sum,
    Row0053Part11.hi_sum,
    Row0053Part12.hi_sum,
    Row0053Part13.hi_sum,
    Row0053Part14.hi_sum,
    Row0053Part15.hi_sum,
    Row0053Part16.hi_sum,
    Row0053Part17.hi_sum,
    Row0053Part18.hi_sum,
    Row0053Part19.hi_sum,
    Row0053Part20.hi_sum,
    Row0053Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (52 : Fin 1000) = true := by
  have hlo : (rowAt (52 : Fin 1000).val).lo = 0x6749bf4ee718129fa2c4a05b53011ccf9c90c9de804531856e7bdcf7d38e7735e8532c941d20465bbacf7965ac87cfd3d8520a35b6df8276537f36c1d3c946728064e4c36231be640c820bc772e926e03be11491d7c97245380865b4918f878d8b310b9650e5d9f32b28f8fa9754aa38fb288015f38819de78710b0d9c9e1711bae4fd03c31fb77146c4d7d7796b92984abac2af6d5ff8894310bad068d8c0d53b96fa737f7a41b7c996b966452aad7a7ce5c46dc428f48af23eba18c64a8ddf02a279f5a007cf0dc5606912483d447451598f9eb3de5202bff024f98371e2a5a9aa1e17ad89b2d51fa39995e9a8b69c19798480ade5e06508612674bf965f927d422a660411618ca65128cfa1f296cea08fbe54403d6a8f58021483e950f295f8edc8e88aebb9a915432d16ea8276e52e4da1c73941ed2514d248a34f54609b2970b3e6ad485f786eb6c44e5b52fdaf7b062549121f7ab1073b7d06ae9f0171c5d0343b91f509f573a71d92f1d55af2bcd9a4cedac811207cf475fc23f1afb607bc9181e6fa25a971aa0b590a92b1a6df549acc064495fd6f265f1499e493440147e6d53535dcb59bf785043238fb2577 := by decide +kernel
  have hden : bracketDen (focusAt (52 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6749bf4ee718129fa2c4a05b53011ccf9c90c9de804531856e7bdcf7d38e7735e8532c941d20465bbacf7965ac87cfd3d8520a35b6df8276537f36c1d3c946728064e4c36231be640c820bc772e926e03be11491d7c97245380865b4918f878d8b310b9650e5d9f32b28f8fa9754aa38fb288015f38819de78710b0d9c9e1711bae4fd03c31fb77146c4d7d7796b92984abac2af6d5ff8894310bad068d8c0d53b96fa737f7a41b7c996b966452aad7a7ce5c46dc428f48af23eba18c64a8ddf02a279f5a007cf0dc5606912483d447451598f9eb3de5202bff024f98371e2a5a9aa1e17ad89b2d51fa39995e9a8b69c19798480ade5e06508612674bf965f927d422a660411618ca65128cfa1f296cea08fbe54403d6a8f58021483e950f295f8edc8e88aebb9a915432d16ea8276e52e4da1c73941ed2514d248a34f54609b2970b3e6ad485f786eb6c44e5b52fdaf7b062549121f7ab1073b7d06ae9f0171c5d0343b91f509f573a71d92f1d55af2bcd9a4cedac811207cf475fc23f1afb607bc9181e6fa25a971aa0b590a92b1a6df549acc064495fd6f265f1499e493440147e6d53535dcb59bf785043238fb2577 : ℤ) + 5 = 0x6749bf4ee718129fa2c4a05b53011ccf9c90c9de804531856e7bdcf7d38e7735e8532c941d20465bbacf7965ac87cfd3d8520a35b6df8276537f36c1d3c946728064e4c36231be640c820bc772e926e03be11491d7c97245380865b4918f878d8b310b9650e5d9f32b28f8fa9754aa38fb288015f38819de78710b0d9c9e1711bae4fd03c31fb77146c4d7d7796b92984abac2af6d5ff8894310bad068d8c0d53b96fa737f7a41b7c996b966452aad7a7ce5c46dc428f48af23eba18c64a8ddf02a279f5a007cf0dc5606912483d447451598f9eb3de5202bff024f98371e2a5a9aa1e17ad89b2d51fa39995e9a8b69c19798480ade5e06508612674bf965f927d422a660411618ca65128cfa1f296cea08fbe54403d6a8f58021483e950f295f8edc8e88aebb9a915432d16ea8276e52e4da1c73941ed2514d248a34f54609b2970b3e6ad485f786eb6c44e5b52fdaf7b062549121f7ab1073b7d06ae9f0171c5d0343b91f509f573a71d92f1d55af2bcd9a4cedac811207cf475fc23f1afb607bc9181e6fa25a971aa0b590a92b1a6df549acc064495fd6f265f1499e493440147e6d53535dcb59bf785043238fb257c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0053 :
    betaHardy (catalogLo (52 : Fin 1000)) * betaHardy (catalogHi (52 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
