import Fujii.HardyHigh.Row0025Part00
import Fujii.HardyHigh.Row0025Part01
import Fujii.HardyHigh.Row0025Part02
import Fujii.HardyHigh.Row0025Part03
import Fujii.HardyHigh.Row0025Part04
import Fujii.HardyHigh.Row0025Part05
import Fujii.HardyHigh.Row0025Part06
import Fujii.HardyHigh.Row0025Part07
import Fujii.HardyHigh.Row0025Part08
import Fujii.HardyHigh.Row0025Part09
import Fujii.HardyHigh.Row0025Part10
import Fujii.HardyHigh.Row0025Part11
import Fujii.HardyHigh.Row0025Part12
import Fujii.HardyHigh.Row0025Part13
import Fujii.HardyHigh.Row0025Part14
import Fujii.HardyHigh.Row0025Part15
import Fujii.HardyHigh.Row0025Part16
import Fujii.HardyHigh.Row0025Part17
import Fujii.HardyHigh.Row0025Part18
import Fujii.HardyHigh.Row0025Part19
import Fujii.HardyHigh.Row0025Part20
import Fujii.HardyHigh.Row0025Part21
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
  ⟨highNodesPart00, Row0025Part00.lo⟩,
  ⟨highNodesPart01, Row0025Part01.lo⟩,
  ⟨highNodesPart02, Row0025Part02.lo⟩,
  ⟨highNodesPart03, Row0025Part03.lo⟩,
  ⟨highNodesPart04, Row0025Part04.lo⟩,
  ⟨highNodesPart05, Row0025Part05.lo⟩,
  ⟨highNodesPart06, Row0025Part06.lo⟩,
  ⟨highNodesPart07, Row0025Part07.lo⟩,
  ⟨highNodesPart08, Row0025Part08.lo⟩,
  ⟨highNodesPart09, Row0025Part09.lo⟩,
  ⟨highNodesPart10, Row0025Part10.lo⟩,
  ⟨highNodesPart11, Row0025Part11.lo⟩,
  ⟨highNodesPart12, Row0025Part12.lo⟩,
  ⟨highNodesPart13, Row0025Part13.lo⟩,
  ⟨highNodesPart14, Row0025Part14.lo⟩,
  ⟨highNodesPart15, Row0025Part15.lo⟩,
  ⟨highNodesPart16, Row0025Part16.lo⟩,
  ⟨highNodesPart17, Row0025Part17.lo⟩,
  ⟨highNodesPart18, Row0025Part18.lo⟩,
  ⟨highNodesPart19, Row0025Part19.lo⟩,
  ⟨highNodesPart20, Row0025Part20.lo⟩,
  ⟨highNodesPart21, Row0025Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x3a1de084678e1d03d1bae79d6b63282e53b0e2db502cda594822d99fe595ec2f0cdeadbd462fb49382144a0254c9af30384bc8629b8dbd5177b1983c1b29d59bcf641100142ffa363cc9ab99b47e2a3865f3881ee89db589f0cfec7cc66178d5d9b64930b8656ee875d2cec8b30b269d1b7bd75d3d1b844d66cb1540ae3e6ae22ba633d219fe2df93ba5dd6cf9bb49694cbc1e30160a8aab96ff425e70184fbfd00869d9ee2cab74885f2806c713290989646aa7b3192e76fd5e7bab2fb6e8b0621104eb869113de3d2b18222d8713e40e1e3d4b014ecdc92efd763938f6f9b1224dabb1468f2c8eeca74e368fdb095852ec2112d6c71f3d0a0085825b0b249c9a954d7def46a1e270e0973a13c0cd107feca008b4d3a3d000d27e10f5fa52082acf8a44d67ec746eb6ab724fcfe0cffc79f0024dc1217579195bf864eab97ee89c0738721d985b2660570816d58ca1aef4b170e11aa3ccb26382eb1e009129222d532143c7b7fcd2ff35a267cfcb080a937dcc3afc80c618c6a527b3791e714f8808b4bc4728601d34ad79b6553a5a1063d2a91a661f825372ad0e28c194b6ce6146dc541aef32698e8fb479b62013694 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0025Part00.lo_sum,
    Row0025Part01.lo_sum,
    Row0025Part02.lo_sum,
    Row0025Part03.lo_sum,
    Row0025Part04.lo_sum,
    Row0025Part05.lo_sum,
    Row0025Part06.lo_sum,
    Row0025Part07.lo_sum,
    Row0025Part08.lo_sum,
    Row0025Part09.lo_sum,
    Row0025Part10.lo_sum,
    Row0025Part11.lo_sum,
    Row0025Part12.lo_sum,
    Row0025Part13.lo_sum,
    Row0025Part14.lo_sum,
    Row0025Part15.lo_sum,
    Row0025Part16.lo_sum,
    Row0025Part17.lo_sum,
    Row0025Part18.lo_sum,
    Row0025Part19.lo_sum,
    Row0025Part20.lo_sum,
    Row0025Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0025Part00.hi⟩,
  ⟨highNodesPart01, Row0025Part01.hi⟩,
  ⟨highNodesPart02, Row0025Part02.hi⟩,
  ⟨highNodesPart03, Row0025Part03.hi⟩,
  ⟨highNodesPart04, Row0025Part04.hi⟩,
  ⟨highNodesPart05, Row0025Part05.hi⟩,
  ⟨highNodesPart06, Row0025Part06.hi⟩,
  ⟨highNodesPart07, Row0025Part07.hi⟩,
  ⟨highNodesPart08, Row0025Part08.hi⟩,
  ⟨highNodesPart09, Row0025Part09.hi⟩,
  ⟨highNodesPart10, Row0025Part10.hi⟩,
  ⟨highNodesPart11, Row0025Part11.hi⟩,
  ⟨highNodesPart12, Row0025Part12.hi⟩,
  ⟨highNodesPart13, Row0025Part13.hi⟩,
  ⟨highNodesPart14, Row0025Part14.hi⟩,
  ⟨highNodesPart15, Row0025Part15.hi⟩,
  ⟨highNodesPart16, Row0025Part16.hi⟩,
  ⟨highNodesPart17, Row0025Part17.hi⟩,
  ⟨highNodesPart18, Row0025Part18.hi⟩,
  ⟨highNodesPart19, Row0025Part19.hi⟩,
  ⟨highNodesPart20, Row0025Part20.hi⟩,
  ⟨highNodesPart21, Row0025Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x3a1de084678e1d03d1bae79d6b63282e53b0e2db502cda594822d99fe595ec2f0cdeadbd462fb49382144a0254c9af30384bc8629b8dbd5177b1983c1b29d59bcf641100142ffa363cc9ab99b47e2a3865f3881ee89db589f0cfec7cc66178d5d9b64930b8656ee875d2cec8b30b269d1b7bd75d3d1b844d66cb1540ae3e6ae22ba633d219fe2df93ba5dd6cf9bb49694cbc1e30160a8aab96ff425e70184fbfd00869d9ee2cab74885f2806c713290989646aa7b3192e76fd5e7bab2fb6e8b0621104eb869113de3d2b18222d8713e40e1e3d4b014ecdc92efd763938f6f9b1224dabb1468f2c8eeca74e368fdb095852ec2112d6c71f3d0a0085825b0b249c9a954d7def46a1e270e0973a13c0cd107feca008b4d3a3d000d27e10f5fa52082acf8a44d67ec746eb6ab724fcfe0cffc79f0024dc1217579195bf864eab97ee89c0738721d985b2660570816d58ca1aef4b170e11aa3ccb26382eb1e009129222d532143c7b7fcd2ff35a267cfcb080a937dcc3afc80c618c6a527b3791e714f8808b4bc4728601d34ad79b6553a5a1063d2a91a661f825372ad0e28c194b6ce6146dc541aef32698e8fb479b62013699 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0025Part00.hi_sum,
    Row0025Part01.hi_sum,
    Row0025Part02.hi_sum,
    Row0025Part03.hi_sum,
    Row0025Part04.hi_sum,
    Row0025Part05.hi_sum,
    Row0025Part06.hi_sum,
    Row0025Part07.hi_sum,
    Row0025Part08.hi_sum,
    Row0025Part09.hi_sum,
    Row0025Part10.hi_sum,
    Row0025Part11.hi_sum,
    Row0025Part12.hi_sum,
    Row0025Part13.hi_sum,
    Row0025Part14.hi_sum,
    Row0025Part15.hi_sum,
    Row0025Part16.hi_sum,
    Row0025Part17.hi_sum,
    Row0025Part18.hi_sum,
    Row0025Part19.hi_sum,
    Row0025Part20.hi_sum,
    Row0025Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (24 : Fin 1000) = true := by
  have hlo : (rowAt (24 : Fin 1000).val).lo = 0x3a1de084678e1d03d1bae79d6b63282e53b0e2db502cda594822d99fe595ec2f0cdeadbd462fb49382144a0254c9af30384bc8629b8dbd5177b1983c1b29d59bcf641100142ffa363cc9ab99b47e2a3865f3881ee89db589f0cfec7cc66178d5d9b64930b8656ee875d2cec8b30b269d1b7bd75d3d1b844d66cb1540ae3e6ae22ba633d219fe2df93ba5dd6cf9bb49694cbc1e30160a8aab96ff425e70184fbfd00869d9ee2cab74885f2806c713290989646aa7b3192e76fd5e7bab2fb6e8b0621104eb869113de3d2b18222d8713e40e1e3d4b014ecdc92efd763938f6f9b1224dabb1468f2c8eeca74e368fdb095852ec2112d6c71f3d0a0085825b0b249c9a954d7def46a1e270e0973a13c0cd107feca008b4d3a3d000d27e10f5fa52082acf8a44d67ec746eb6ab724fcfe0cffc79f0024dc1217579195bf864eab97ee89c0738721d985b2660570816d58ca1aef4b170e11aa3ccb26382eb1e009129222d532143c7b7fcd2ff35a267cfcb080a937dcc3afc80c618c6a527b3791e714f8808b4bc4728601d34ad79b6553a5a1063d2a91a661f825372ad0e28c194b6ce6146dc541aef32698e8fb479b62013694 := by decide +kernel
  have hden : bracketDen (focusAt (24 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x3a1de084678e1d03d1bae79d6b63282e53b0e2db502cda594822d99fe595ec2f0cdeadbd462fb49382144a0254c9af30384bc8629b8dbd5177b1983c1b29d59bcf641100142ffa363cc9ab99b47e2a3865f3881ee89db589f0cfec7cc66178d5d9b64930b8656ee875d2cec8b30b269d1b7bd75d3d1b844d66cb1540ae3e6ae22ba633d219fe2df93ba5dd6cf9bb49694cbc1e30160a8aab96ff425e70184fbfd00869d9ee2cab74885f2806c713290989646aa7b3192e76fd5e7bab2fb6e8b0621104eb869113de3d2b18222d8713e40e1e3d4b014ecdc92efd763938f6f9b1224dabb1468f2c8eeca74e368fdb095852ec2112d6c71f3d0a0085825b0b249c9a954d7def46a1e270e0973a13c0cd107feca008b4d3a3d000d27e10f5fa52082acf8a44d67ec746eb6ab724fcfe0cffc79f0024dc1217579195bf864eab97ee89c0738721d985b2660570816d58ca1aef4b170e11aa3ccb26382eb1e009129222d532143c7b7fcd2ff35a267cfcb080a937dcc3afc80c618c6a527b3791e714f8808b4bc4728601d34ad79b6553a5a1063d2a91a661f825372ad0e28c194b6ce6146dc541aef32698e8fb479b62013694 : ℤ) + 5 = 0x3a1de084678e1d03d1bae79d6b63282e53b0e2db502cda594822d99fe595ec2f0cdeadbd462fb49382144a0254c9af30384bc8629b8dbd5177b1983c1b29d59bcf641100142ffa363cc9ab99b47e2a3865f3881ee89db589f0cfec7cc66178d5d9b64930b8656ee875d2cec8b30b269d1b7bd75d3d1b844d66cb1540ae3e6ae22ba633d219fe2df93ba5dd6cf9bb49694cbc1e30160a8aab96ff425e70184fbfd00869d9ee2cab74885f2806c713290989646aa7b3192e76fd5e7bab2fb6e8b0621104eb869113de3d2b18222d8713e40e1e3d4b014ecdc92efd763938f6f9b1224dabb1468f2c8eeca74e368fdb095852ec2112d6c71f3d0a0085825b0b249c9a954d7def46a1e270e0973a13c0cd107feca008b4d3a3d000d27e10f5fa52082acf8a44d67ec746eb6ab724fcfe0cffc79f0024dc1217579195bf864eab97ee89c0738721d985b2660570816d58ca1aef4b170e11aa3ccb26382eb1e009129222d532143c7b7fcd2ff35a267cfcb080a937dcc3afc80c618c6a527b3791e714f8808b4bc4728601d34ad79b6553a5a1063d2a91a661f825372ad0e28c194b6ce6146dc541aef32698e8fb479b62013699 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0025 :
    betaHardy (catalogLo (24 : Fin 1000)) * betaHardy (catalogHi (24 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
