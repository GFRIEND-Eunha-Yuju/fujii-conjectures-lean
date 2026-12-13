import Fujii.HardyHigh.Row0087Part00
import Fujii.HardyHigh.Row0087Part01
import Fujii.HardyHigh.Row0087Part02
import Fujii.HardyHigh.Row0087Part03
import Fujii.HardyHigh.Row0087Part04
import Fujii.HardyHigh.Row0087Part05
import Fujii.HardyHigh.Row0087Part06
import Fujii.HardyHigh.Row0087Part07
import Fujii.HardyHigh.Row0087Part08
import Fujii.HardyHigh.Row0087Part09
import Fujii.HardyHigh.Row0087Part10
import Fujii.HardyHigh.Row0087Part11
import Fujii.HardyHigh.Row0087Part12
import Fujii.HardyHigh.Row0087Part13
import Fujii.HardyHigh.Row0087Part14
import Fujii.HardyHigh.Row0087Part15
import Fujii.HardyHigh.Row0087Part16
import Fujii.HardyHigh.Row0087Part17
import Fujii.HardyHigh.Row0087Part18
import Fujii.HardyHigh.Row0087Part19
import Fujii.HardyHigh.Row0087Part20
import Fujii.HardyHigh.Row0087Part21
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
  ⟨highNodesPart00, Row0087Part00.lo⟩,
  ⟨highNodesPart01, Row0087Part01.lo⟩,
  ⟨highNodesPart02, Row0087Part02.lo⟩,
  ⟨highNodesPart03, Row0087Part03.lo⟩,
  ⟨highNodesPart04, Row0087Part04.lo⟩,
  ⟨highNodesPart05, Row0087Part05.lo⟩,
  ⟨highNodesPart06, Row0087Part06.lo⟩,
  ⟨highNodesPart07, Row0087Part07.lo⟩,
  ⟨highNodesPart08, Row0087Part08.lo⟩,
  ⟨highNodesPart09, Row0087Part09.lo⟩,
  ⟨highNodesPart10, Row0087Part10.lo⟩,
  ⟨highNodesPart11, Row0087Part11.lo⟩,
  ⟨highNodesPart12, Row0087Part12.lo⟩,
  ⟨highNodesPart13, Row0087Part13.lo⟩,
  ⟨highNodesPart14, Row0087Part14.lo⟩,
  ⟨highNodesPart15, Row0087Part15.lo⟩,
  ⟨highNodesPart16, Row0087Part16.lo⟩,
  ⟨highNodesPart17, Row0087Part17.lo⟩,
  ⟨highNodesPart18, Row0087Part18.lo⟩,
  ⟨highNodesPart19, Row0087Part19.lo⟩,
  ⟨highNodesPart20, Row0087Part20.lo⟩,
  ⟨highNodesPart21, Row0087Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x97f644d2efe1f710e48f0a3a07fbb79224ead7c9e33bc2609e5d9898eaaa375e942e15b9cd6900a49249594642579fe4b595982628d8d5c4030a7a374d4888d883fcbc4ba5dafce444fab867ba46eca04504105229a2fb558a7f0a87fd561e245970942b973f3d2618acf78ad8423f08a75f2a32ba3c5d29e04c9f86a6a990f9baf278cba8f1aff52c3305922cfe46e775af1154ba4ae1f605036d22f5a546c43aeefec4e016acab5ef2f604779bd23cfe602b5e752fda362b0503e25ed1655040bd1f2f1c14789f695e62bf6269b327d1a67ccf4118466eb1ca157ce38cf709eaab696ccb510a651abe69f92ae32635b22c9b0fd5b519a4d43ce6f82fc7738edd73f6ab0d6006ed313e49e9639351df21d7b971a2fa74faa1b89b4eb67afc51b0aa7fc49f1d612eb7825ed458cec6b4417c1f6a7ae6a9f0691604052343653cec351003049e989e357843007e252b872b1b19fdfd12a45788b13255fc3650e3f425c4c4af7ed3d81303a1431b3b160a654ad7df805215e34c1dcd680a8b3e6fae6154c956dcd84961e72430ba6ff382bd1f169e7fb79d2d39daa8b9fabdc23dd698a9d1f5ae13c49ad0cda765740aeaff (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0087Part00.lo_sum,
    Row0087Part01.lo_sum,
    Row0087Part02.lo_sum,
    Row0087Part03.lo_sum,
    Row0087Part04.lo_sum,
    Row0087Part05.lo_sum,
    Row0087Part06.lo_sum,
    Row0087Part07.lo_sum,
    Row0087Part08.lo_sum,
    Row0087Part09.lo_sum,
    Row0087Part10.lo_sum,
    Row0087Part11.lo_sum,
    Row0087Part12.lo_sum,
    Row0087Part13.lo_sum,
    Row0087Part14.lo_sum,
    Row0087Part15.lo_sum,
    Row0087Part16.lo_sum,
    Row0087Part17.lo_sum,
    Row0087Part18.lo_sum,
    Row0087Part19.lo_sum,
    Row0087Part20.lo_sum,
    Row0087Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0087Part00.hi⟩,
  ⟨highNodesPart01, Row0087Part01.hi⟩,
  ⟨highNodesPart02, Row0087Part02.hi⟩,
  ⟨highNodesPart03, Row0087Part03.hi⟩,
  ⟨highNodesPart04, Row0087Part04.hi⟩,
  ⟨highNodesPart05, Row0087Part05.hi⟩,
  ⟨highNodesPart06, Row0087Part06.hi⟩,
  ⟨highNodesPart07, Row0087Part07.hi⟩,
  ⟨highNodesPart08, Row0087Part08.hi⟩,
  ⟨highNodesPart09, Row0087Part09.hi⟩,
  ⟨highNodesPart10, Row0087Part10.hi⟩,
  ⟨highNodesPart11, Row0087Part11.hi⟩,
  ⟨highNodesPart12, Row0087Part12.hi⟩,
  ⟨highNodesPart13, Row0087Part13.hi⟩,
  ⟨highNodesPart14, Row0087Part14.hi⟩,
  ⟨highNodesPart15, Row0087Part15.hi⟩,
  ⟨highNodesPart16, Row0087Part16.hi⟩,
  ⟨highNodesPart17, Row0087Part17.hi⟩,
  ⟨highNodesPart18, Row0087Part18.hi⟩,
  ⟨highNodesPart19, Row0087Part19.hi⟩,
  ⟨highNodesPart20, Row0087Part20.hi⟩,
  ⟨highNodesPart21, Row0087Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x97f644d2efe1f710e48f0a3a07fbb79224ead7c9e33bc2609e5d9898eaaa375e942e15b9cd6900a49249594642579fe4b595982628d8d5c4030a7a374d4888d883fcbc4ba5dafce444fab867ba46eca04504105229a2fb558a7f0a87fd561e245970942b973f3d2618acf78ad8423f08a75f2a32ba3c5d29e04c9f86a6a990f9baf278cba8f1aff52c3305922cfe46e775af1154ba4ae1f605036d22f5a546c43aeefec4e016acab5ef2f604779bd23cfe602b5e752fda362b0503e25ed1655040bd1f2f1c14789f695e62bf6269b327d1a67ccf4118466eb1ca157ce38cf709eaab696ccb510a651abe69f92ae32635b22c9b0fd5b519a4d43ce6f82fc7738edd73f6ab0d6006ed313e49e9639351df21d7b971a2fa74faa1b89b4eb67afc51b0aa7fc49f1d612eb7825ed458cec6b4417c1f6a7ae6a9f0691604052343653cec351003049e989e357843007e252b872b1b19fdfd12a45788b13255fc3650e3f425c4c4af7ed3d81303a1431b3b160a654ad7df805215e34c1dcd680a8b3e6fae6154c956dcd84961e72430ba6ff382bd1f169e7fb79d2d39daa8b9fabdc23dd698a9d1f5ae13c49ad0cda765740aeb04 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0087Part00.hi_sum,
    Row0087Part01.hi_sum,
    Row0087Part02.hi_sum,
    Row0087Part03.hi_sum,
    Row0087Part04.hi_sum,
    Row0087Part05.hi_sum,
    Row0087Part06.hi_sum,
    Row0087Part07.hi_sum,
    Row0087Part08.hi_sum,
    Row0087Part09.hi_sum,
    Row0087Part10.hi_sum,
    Row0087Part11.hi_sum,
    Row0087Part12.hi_sum,
    Row0087Part13.hi_sum,
    Row0087Part14.hi_sum,
    Row0087Part15.hi_sum,
    Row0087Part16.hi_sum,
    Row0087Part17.hi_sum,
    Row0087Part18.hi_sum,
    Row0087Part19.hi_sum,
    Row0087Part20.hi_sum,
    Row0087Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (86 : Fin 1000) = true := by
  have hlo : (rowAt (86 : Fin 1000).val).lo = 0x97f644d2efe1f710e48f0a3a07fbb79224ead7c9e33bc2609e5d9898eaaa375e942e15b9cd6900a49249594642579fe4b595982628d8d5c4030a7a374d4888d883fcbc4ba5dafce444fab867ba46eca04504105229a2fb558a7f0a87fd561e245970942b973f3d2618acf78ad8423f08a75f2a32ba3c5d29e04c9f86a6a990f9baf278cba8f1aff52c3305922cfe46e775af1154ba4ae1f605036d22f5a546c43aeefec4e016acab5ef2f604779bd23cfe602b5e752fda362b0503e25ed1655040bd1f2f1c14789f695e62bf6269b327d1a67ccf4118466eb1ca157ce38cf709eaab696ccb510a651abe69f92ae32635b22c9b0fd5b519a4d43ce6f82fc7738edd73f6ab0d6006ed313e49e9639351df21d7b971a2fa74faa1b89b4eb67afc51b0aa7fc49f1d612eb7825ed458cec6b4417c1f6a7ae6a9f0691604052343653cec351003049e989e357843007e252b872b1b19fdfd12a45788b13255fc3650e3f425c4c4af7ed3d81303a1431b3b160a654ad7df805215e34c1dcd680a8b3e6fae6154c956dcd84961e72430ba6ff382bd1f169e7fb79d2d39daa8b9fabdc23dd698a9d1f5ae13c49ad0cda765740aeaff := by decide +kernel
  have hden : bracketDen (focusAt (86 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x97f644d2efe1f710e48f0a3a07fbb79224ead7c9e33bc2609e5d9898eaaa375e942e15b9cd6900a49249594642579fe4b595982628d8d5c4030a7a374d4888d883fcbc4ba5dafce444fab867ba46eca04504105229a2fb558a7f0a87fd561e245970942b973f3d2618acf78ad8423f08a75f2a32ba3c5d29e04c9f86a6a990f9baf278cba8f1aff52c3305922cfe46e775af1154ba4ae1f605036d22f5a546c43aeefec4e016acab5ef2f604779bd23cfe602b5e752fda362b0503e25ed1655040bd1f2f1c14789f695e62bf6269b327d1a67ccf4118466eb1ca157ce38cf709eaab696ccb510a651abe69f92ae32635b22c9b0fd5b519a4d43ce6f82fc7738edd73f6ab0d6006ed313e49e9639351df21d7b971a2fa74faa1b89b4eb67afc51b0aa7fc49f1d612eb7825ed458cec6b4417c1f6a7ae6a9f0691604052343653cec351003049e989e357843007e252b872b1b19fdfd12a45788b13255fc3650e3f425c4c4af7ed3d81303a1431b3b160a654ad7df805215e34c1dcd680a8b3e6fae6154c956dcd84961e72430ba6ff382bd1f169e7fb79d2d39daa8b9fabdc23dd698a9d1f5ae13c49ad0cda765740aeaff : ℤ) + 5 = 0x97f644d2efe1f710e48f0a3a07fbb79224ead7c9e33bc2609e5d9898eaaa375e942e15b9cd6900a49249594642579fe4b595982628d8d5c4030a7a374d4888d883fcbc4ba5dafce444fab867ba46eca04504105229a2fb558a7f0a87fd561e245970942b973f3d2618acf78ad8423f08a75f2a32ba3c5d29e04c9f86a6a990f9baf278cba8f1aff52c3305922cfe46e775af1154ba4ae1f605036d22f5a546c43aeefec4e016acab5ef2f604779bd23cfe602b5e752fda362b0503e25ed1655040bd1f2f1c14789f695e62bf6269b327d1a67ccf4118466eb1ca157ce38cf709eaab696ccb510a651abe69f92ae32635b22c9b0fd5b519a4d43ce6f82fc7738edd73f6ab0d6006ed313e49e9639351df21d7b971a2fa74faa1b89b4eb67afc51b0aa7fc49f1d612eb7825ed458cec6b4417c1f6a7ae6a9f0691604052343653cec351003049e989e357843007e252b872b1b19fdfd12a45788b13255fc3650e3f425c4c4af7ed3d81303a1431b3b160a654ad7df805215e34c1dcd680a8b3e6fae6154c956dcd84961e72430ba6ff382bd1f169e7fb79d2d39daa8b9fabdc23dd698a9d1f5ae13c49ad0cda765740aeb04 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0087 :
    betaHardy (catalogLo (86 : Fin 1000)) * betaHardy (catalogHi (86 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
