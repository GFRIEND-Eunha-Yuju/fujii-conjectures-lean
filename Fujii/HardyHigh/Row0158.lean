import Fujii.HardyHigh.Row0158Part00
import Fujii.HardyHigh.Row0158Part01
import Fujii.HardyHigh.Row0158Part02
import Fujii.HardyHigh.Row0158Part03
import Fujii.HardyHigh.Row0158Part04
import Fujii.HardyHigh.Row0158Part05
import Fujii.HardyHigh.Row0158Part06
import Fujii.HardyHigh.Row0158Part07
import Fujii.HardyHigh.Row0158Part08
import Fujii.HardyHigh.Row0158Part09
import Fujii.HardyHigh.Row0158Part10
import Fujii.HardyHigh.Row0158Part11
import Fujii.HardyHigh.Row0158Part12
import Fujii.HardyHigh.Row0158Part13
import Fujii.HardyHigh.Row0158Part14
import Fujii.HardyHigh.Row0158Part15
import Fujii.HardyHigh.Row0158Part16
import Fujii.HardyHigh.Row0158Part17
import Fujii.HardyHigh.Row0158Part18
import Fujii.HardyHigh.Row0158Part19
import Fujii.HardyHigh.Row0158Part20
import Fujii.HardyHigh.Row0158Part21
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
  ⟨highNodesPart00, Row0158Part00.lo⟩,
  ⟨highNodesPart01, Row0158Part01.lo⟩,
  ⟨highNodesPart02, Row0158Part02.lo⟩,
  ⟨highNodesPart03, Row0158Part03.lo⟩,
  ⟨highNodesPart04, Row0158Part04.lo⟩,
  ⟨highNodesPart05, Row0158Part05.lo⟩,
  ⟨highNodesPart06, Row0158Part06.lo⟩,
  ⟨highNodesPart07, Row0158Part07.lo⟩,
  ⟨highNodesPart08, Row0158Part08.lo⟩,
  ⟨highNodesPart09, Row0158Part09.lo⟩,
  ⟨highNodesPart10, Row0158Part10.lo⟩,
  ⟨highNodesPart11, Row0158Part11.lo⟩,
  ⟨highNodesPart12, Row0158Part12.lo⟩,
  ⟨highNodesPart13, Row0158Part13.lo⟩,
  ⟨highNodesPart14, Row0158Part14.lo⟩,
  ⟨highNodesPart15, Row0158Part15.lo⟩,
  ⟨highNodesPart16, Row0158Part16.lo⟩,
  ⟨highNodesPart17, Row0158Part17.lo⟩,
  ⟨highNodesPart18, Row0158Part18.lo⟩,
  ⟨highNodesPart19, Row0158Part19.lo⟩,
  ⟨highNodesPart20, Row0158Part20.lo⟩,
  ⟨highNodesPart21, Row0158Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf4835f042bd8855b3054a0b16ce32dbb69bb29c0386999280dcf5088da81801455378227872a05e891b9b970bd7e908932eed712bf3b19d1d3864f8cbaf68faf7e33eef678d2fbc3c1a48eea01971052badf0a971805143fb377072ebdcf626433f5e84e750f45e1e4d3a75f95c08e22c0f172709ba3baa12b8be8b20e6d0d7ac3366f14fda84a2a32fb134e097a03e75515511e7831f7a82bf1431958cd51eeba720269f252839345971f18cb1d0eed9a94c3e4bcc8de77de90ff07b66f69206404ab759b04a19bc917a5677cca91301fb03148d87bdaea180fd03ca103486e5a169783f7faf318ad44bb8934a911753c7f3dd74b58bb257feed242250f1b3132eb52d8533ec72b9a99b8b84c98134e54a7bf83c95dd0576dd8d73392dcdb6a2c42f81e70d271264d630366a04703e2d9c07fa3c1f3a32ef5c6b38d2bfcdea17c1c78a9926a86e5ba0c30e82d3310630c4ff69348a360a0b42e8814a156a4ad24822241afefc62e8b2e443c03d61623bc859dd89fdd39520b7f275714e46411069aaab058d8b9e3ca1656fcb8ffc1a651186311e8440527399cf89d1a4be5c2690c89fee959dc07345bae60c4ba427b8f (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0158Part00.lo_sum,
    Row0158Part01.lo_sum,
    Row0158Part02.lo_sum,
    Row0158Part03.lo_sum,
    Row0158Part04.lo_sum,
    Row0158Part05.lo_sum,
    Row0158Part06.lo_sum,
    Row0158Part07.lo_sum,
    Row0158Part08.lo_sum,
    Row0158Part09.lo_sum,
    Row0158Part10.lo_sum,
    Row0158Part11.lo_sum,
    Row0158Part12.lo_sum,
    Row0158Part13.lo_sum,
    Row0158Part14.lo_sum,
    Row0158Part15.lo_sum,
    Row0158Part16.lo_sum,
    Row0158Part17.lo_sum,
    Row0158Part18.lo_sum,
    Row0158Part19.lo_sum,
    Row0158Part20.lo_sum,
    Row0158Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0158Part00.hi⟩,
  ⟨highNodesPart01, Row0158Part01.hi⟩,
  ⟨highNodesPart02, Row0158Part02.hi⟩,
  ⟨highNodesPart03, Row0158Part03.hi⟩,
  ⟨highNodesPart04, Row0158Part04.hi⟩,
  ⟨highNodesPart05, Row0158Part05.hi⟩,
  ⟨highNodesPart06, Row0158Part06.hi⟩,
  ⟨highNodesPart07, Row0158Part07.hi⟩,
  ⟨highNodesPart08, Row0158Part08.hi⟩,
  ⟨highNodesPart09, Row0158Part09.hi⟩,
  ⟨highNodesPart10, Row0158Part10.hi⟩,
  ⟨highNodesPart11, Row0158Part11.hi⟩,
  ⟨highNodesPart12, Row0158Part12.hi⟩,
  ⟨highNodesPart13, Row0158Part13.hi⟩,
  ⟨highNodesPart14, Row0158Part14.hi⟩,
  ⟨highNodesPart15, Row0158Part15.hi⟩,
  ⟨highNodesPart16, Row0158Part16.hi⟩,
  ⟨highNodesPart17, Row0158Part17.hi⟩,
  ⟨highNodesPart18, Row0158Part18.hi⟩,
  ⟨highNodesPart19, Row0158Part19.hi⟩,
  ⟨highNodesPart20, Row0158Part20.hi⟩,
  ⟨highNodesPart21, Row0158Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf4835f042bd8855b3054a0b16ce32dbb69bb29c0386999280dcf5088da81801455378227872a05e891b9b970bd7e908932eed712bf3b19d1d3864f8cbaf68faf7e33eef678d2fbc3c1a48eea01971052badf0a971805143fb377072ebdcf626433f5e84e750f45e1e4d3a75f95c08e22c0f172709ba3baa12b8be8b20e6d0d7ac3366f14fda84a2a32fb134e097a03e75515511e7831f7a82bf1431958cd51eeba720269f252839345971f18cb1d0eed9a94c3e4bcc8de77de90ff07b66f69206404ab759b04a19bc917a5677cca91301fb03148d87bdaea180fd03ca103486e5a169783f7faf318ad44bb8934a911753c7f3dd74b58bb257feed242250f1b3132eb52d8533ec72b9a99b8b84c98134e54a7bf83c95dd0576dd8d73392dcdb6a2c42f81e70d271264d630366a04703e2d9c07fa3c1f3a32ef5c6b38d2bfcdea17c1c78a9926a86e5ba0c30e82d3310630c4ff69348a360a0b42e8814a156a4ad24822241afefc62e8b2e443c03d61623bc859dd89fdd39520b7f275714e46411069aaab058d8b9e3ca1656fcb8ffc1a651186311e8440527399cf89d1a4be5c2690c89fee959dc07345bae60c4ba427b94 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0158Part00.hi_sum,
    Row0158Part01.hi_sum,
    Row0158Part02.hi_sum,
    Row0158Part03.hi_sum,
    Row0158Part04.hi_sum,
    Row0158Part05.hi_sum,
    Row0158Part06.hi_sum,
    Row0158Part07.hi_sum,
    Row0158Part08.hi_sum,
    Row0158Part09.hi_sum,
    Row0158Part10.hi_sum,
    Row0158Part11.hi_sum,
    Row0158Part12.hi_sum,
    Row0158Part13.hi_sum,
    Row0158Part14.hi_sum,
    Row0158Part15.hi_sum,
    Row0158Part16.hi_sum,
    Row0158Part17.hi_sum,
    Row0158Part18.hi_sum,
    Row0158Part19.hi_sum,
    Row0158Part20.hi_sum,
    Row0158Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (157 : Fin 1000) = true := by
  have hlo : (rowAt (157 : Fin 1000).val).lo = 0xf4835f042bd8855b3054a0b16ce32dbb69bb29c0386999280dcf5088da81801455378227872a05e891b9b970bd7e908932eed712bf3b19d1d3864f8cbaf68faf7e33eef678d2fbc3c1a48eea01971052badf0a971805143fb377072ebdcf626433f5e84e750f45e1e4d3a75f95c08e22c0f172709ba3baa12b8be8b20e6d0d7ac3366f14fda84a2a32fb134e097a03e75515511e7831f7a82bf1431958cd51eeba720269f252839345971f18cb1d0eed9a94c3e4bcc8de77de90ff07b66f69206404ab759b04a19bc917a5677cca91301fb03148d87bdaea180fd03ca103486e5a169783f7faf318ad44bb8934a911753c7f3dd74b58bb257feed242250f1b3132eb52d8533ec72b9a99b8b84c98134e54a7bf83c95dd0576dd8d73392dcdb6a2c42f81e70d271264d630366a04703e2d9c07fa3c1f3a32ef5c6b38d2bfcdea17c1c78a9926a86e5ba0c30e82d3310630c4ff69348a360a0b42e8814a156a4ad24822241afefc62e8b2e443c03d61623bc859dd89fdd39520b7f275714e46411069aaab058d8b9e3ca1656fcb8ffc1a651186311e8440527399cf89d1a4be5c2690c89fee959dc07345bae60c4ba427b8f := by decide +kernel
  have hden : bracketDen (focusAt (157 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf4835f042bd8855b3054a0b16ce32dbb69bb29c0386999280dcf5088da81801455378227872a05e891b9b970bd7e908932eed712bf3b19d1d3864f8cbaf68faf7e33eef678d2fbc3c1a48eea01971052badf0a971805143fb377072ebdcf626433f5e84e750f45e1e4d3a75f95c08e22c0f172709ba3baa12b8be8b20e6d0d7ac3366f14fda84a2a32fb134e097a03e75515511e7831f7a82bf1431958cd51eeba720269f252839345971f18cb1d0eed9a94c3e4bcc8de77de90ff07b66f69206404ab759b04a19bc917a5677cca91301fb03148d87bdaea180fd03ca103486e5a169783f7faf318ad44bb8934a911753c7f3dd74b58bb257feed242250f1b3132eb52d8533ec72b9a99b8b84c98134e54a7bf83c95dd0576dd8d73392dcdb6a2c42f81e70d271264d630366a04703e2d9c07fa3c1f3a32ef5c6b38d2bfcdea17c1c78a9926a86e5ba0c30e82d3310630c4ff69348a360a0b42e8814a156a4ad24822241afefc62e8b2e443c03d61623bc859dd89fdd39520b7f275714e46411069aaab058d8b9e3ca1656fcb8ffc1a651186311e8440527399cf89d1a4be5c2690c89fee959dc07345bae60c4ba427b8f : ℤ) + 5 = 0xf4835f042bd8855b3054a0b16ce32dbb69bb29c0386999280dcf5088da81801455378227872a05e891b9b970bd7e908932eed712bf3b19d1d3864f8cbaf68faf7e33eef678d2fbc3c1a48eea01971052badf0a971805143fb377072ebdcf626433f5e84e750f45e1e4d3a75f95c08e22c0f172709ba3baa12b8be8b20e6d0d7ac3366f14fda84a2a32fb134e097a03e75515511e7831f7a82bf1431958cd51eeba720269f252839345971f18cb1d0eed9a94c3e4bcc8de77de90ff07b66f69206404ab759b04a19bc917a5677cca91301fb03148d87bdaea180fd03ca103486e5a169783f7faf318ad44bb8934a911753c7f3dd74b58bb257feed242250f1b3132eb52d8533ec72b9a99b8b84c98134e54a7bf83c95dd0576dd8d73392dcdb6a2c42f81e70d271264d630366a04703e2d9c07fa3c1f3a32ef5c6b38d2bfcdea17c1c78a9926a86e5ba0c30e82d3310630c4ff69348a360a0b42e8814a156a4ad24822241afefc62e8b2e443c03d61623bc859dd89fdd39520b7f275714e46411069aaab058d8b9e3ca1656fcb8ffc1a651186311e8440527399cf89d1a4be5c2690c89fee959dc07345bae60c4ba427b94 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0158 :
    betaHardy (catalogLo (157 : Fin 1000)) * betaHardy (catalogHi (157 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
