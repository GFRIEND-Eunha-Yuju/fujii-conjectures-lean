import Fujii.HardyHigh.Row0026Part00
import Fujii.HardyHigh.Row0026Part01
import Fujii.HardyHigh.Row0026Part02
import Fujii.HardyHigh.Row0026Part03
import Fujii.HardyHigh.Row0026Part04
import Fujii.HardyHigh.Row0026Part05
import Fujii.HardyHigh.Row0026Part06
import Fujii.HardyHigh.Row0026Part07
import Fujii.HardyHigh.Row0026Part08
import Fujii.HardyHigh.Row0026Part09
import Fujii.HardyHigh.Row0026Part10
import Fujii.HardyHigh.Row0026Part11
import Fujii.HardyHigh.Row0026Part12
import Fujii.HardyHigh.Row0026Part13
import Fujii.HardyHigh.Row0026Part14
import Fujii.HardyHigh.Row0026Part15
import Fujii.HardyHigh.Row0026Part16
import Fujii.HardyHigh.Row0026Part17
import Fujii.HardyHigh.Row0026Part18
import Fujii.HardyHigh.Row0026Part19
import Fujii.HardyHigh.Row0026Part20
import Fujii.HardyHigh.Row0026Part21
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
  ⟨highNodesPart00, Row0026Part00.lo⟩,
  ⟨highNodesPart01, Row0026Part01.lo⟩,
  ⟨highNodesPart02, Row0026Part02.lo⟩,
  ⟨highNodesPart03, Row0026Part03.lo⟩,
  ⟨highNodesPart04, Row0026Part04.lo⟩,
  ⟨highNodesPart05, Row0026Part05.lo⟩,
  ⟨highNodesPart06, Row0026Part06.lo⟩,
  ⟨highNodesPart07, Row0026Part07.lo⟩,
  ⟨highNodesPart08, Row0026Part08.lo⟩,
  ⟨highNodesPart09, Row0026Part09.lo⟩,
  ⟨highNodesPart10, Row0026Part10.lo⟩,
  ⟨highNodesPart11, Row0026Part11.lo⟩,
  ⟨highNodesPart12, Row0026Part12.lo⟩,
  ⟨highNodesPart13, Row0026Part13.lo⟩,
  ⟨highNodesPart14, Row0026Part14.lo⟩,
  ⟨highNodesPart15, Row0026Part15.lo⟩,
  ⟨highNodesPart16, Row0026Part16.lo⟩,
  ⟨highNodesPart17, Row0026Part17.lo⟩,
  ⟨highNodesPart18, Row0026Part18.lo⟩,
  ⟨highNodesPart19, Row0026Part19.lo⟩,
  ⟨highNodesPart20, Row0026Part20.lo⟩,
  ⟨highNodesPart21, Row0026Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x3c6bf572034173095b140e22b47d0e4df301ed4bb383150b7833aab5f066d883459b1e52bf99f432239bf76a434effa0fa56ae49236f9b7b553bd8c87e9e71edb83e60a871e980673608867f26f48e057783d567f2aefd27b2d599c372a24a0abadcfa1b9994194da311b1e189f0f090e6fd52ff459f1a5b142dbcc5387572f300fb1eb469684b14b4dd4e0b6eab9b2d0587cae0f9d32f5432ab5e5ce4af709cb133459102aa1c47c787839e54d461a8ed5e1be9dcdbd6eec0e757d3f4b78ce77de49821e4cf164d510b2388c57b07ac7fc6b06728a90a335179b483dcf42c17835f503fbbe9a7731dedb81aeed2243220d9cd408d0971577f9d729273b375e2da798ecd851f3050494e4ec220e2b9736dd59a897b575847ced775a54288c1b6a81d62d1c346e19fc5ac291affcebe25739954b1f441d0041c417794d5d56acf9f546c769e59890efc35bb7cc72fb2bc0998c6531ae5ffb7f96688045db4094821100dfb6582c7b9b318c603f3173b3f3fd2e4455bc82d92756f56e27072eab5c58ce3f1824a5f8c6a8bd7ddb437b47f1d553b6395b00744d00392eddb85839deacec24439867344af22608938cd197b7f (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0026Part00.lo_sum,
    Row0026Part01.lo_sum,
    Row0026Part02.lo_sum,
    Row0026Part03.lo_sum,
    Row0026Part04.lo_sum,
    Row0026Part05.lo_sum,
    Row0026Part06.lo_sum,
    Row0026Part07.lo_sum,
    Row0026Part08.lo_sum,
    Row0026Part09.lo_sum,
    Row0026Part10.lo_sum,
    Row0026Part11.lo_sum,
    Row0026Part12.lo_sum,
    Row0026Part13.lo_sum,
    Row0026Part14.lo_sum,
    Row0026Part15.lo_sum,
    Row0026Part16.lo_sum,
    Row0026Part17.lo_sum,
    Row0026Part18.lo_sum,
    Row0026Part19.lo_sum,
    Row0026Part20.lo_sum,
    Row0026Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0026Part00.hi⟩,
  ⟨highNodesPart01, Row0026Part01.hi⟩,
  ⟨highNodesPart02, Row0026Part02.hi⟩,
  ⟨highNodesPart03, Row0026Part03.hi⟩,
  ⟨highNodesPart04, Row0026Part04.hi⟩,
  ⟨highNodesPart05, Row0026Part05.hi⟩,
  ⟨highNodesPart06, Row0026Part06.hi⟩,
  ⟨highNodesPart07, Row0026Part07.hi⟩,
  ⟨highNodesPart08, Row0026Part08.hi⟩,
  ⟨highNodesPart09, Row0026Part09.hi⟩,
  ⟨highNodesPart10, Row0026Part10.hi⟩,
  ⟨highNodesPart11, Row0026Part11.hi⟩,
  ⟨highNodesPart12, Row0026Part12.hi⟩,
  ⟨highNodesPart13, Row0026Part13.hi⟩,
  ⟨highNodesPart14, Row0026Part14.hi⟩,
  ⟨highNodesPart15, Row0026Part15.hi⟩,
  ⟨highNodesPart16, Row0026Part16.hi⟩,
  ⟨highNodesPart17, Row0026Part17.hi⟩,
  ⟨highNodesPart18, Row0026Part18.hi⟩,
  ⟨highNodesPart19, Row0026Part19.hi⟩,
  ⟨highNodesPart20, Row0026Part20.hi⟩,
  ⟨highNodesPart21, Row0026Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x3c6bf572034173095b140e22b47d0e4df301ed4bb383150b7833aab5f066d883459b1e52bf99f432239bf76a434effa0fa56ae49236f9b7b553bd8c87e9e71edb83e60a871e980673608867f26f48e057783d567f2aefd27b2d599c372a24a0abadcfa1b9994194da311b1e189f0f090e6fd52ff459f1a5b142dbcc5387572f300fb1eb469684b14b4dd4e0b6eab9b2d0587cae0f9d32f5432ab5e5ce4af709cb133459102aa1c47c787839e54d461a8ed5e1be9dcdbd6eec0e757d3f4b78ce77de49821e4cf164d510b2388c57b07ac7fc6b06728a90a335179b483dcf42c17835f503fbbe9a7731dedb81aeed2243220d9cd408d0971577f9d729273b375e2da798ecd851f3050494e4ec220e2b9736dd59a897b575847ced775a54288c1b6a81d62d1c346e19fc5ac291affcebe25739954b1f441d0041c417794d5d56acf9f546c769e59890efc35bb7cc72fb2bc0998c6531ae5ffb7f96688045db4094821100dfb6582c7b9b318c603f3173b3f3fd2e4455bc82d92756f56e27072eab5c58ce3f1824a5f8c6a8bd7ddb437b47f1d553b6395b00744d00392eddb85839deacec24439867344af22608938cd197b84 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0026Part00.hi_sum,
    Row0026Part01.hi_sum,
    Row0026Part02.hi_sum,
    Row0026Part03.hi_sum,
    Row0026Part04.hi_sum,
    Row0026Part05.hi_sum,
    Row0026Part06.hi_sum,
    Row0026Part07.hi_sum,
    Row0026Part08.hi_sum,
    Row0026Part09.hi_sum,
    Row0026Part10.hi_sum,
    Row0026Part11.hi_sum,
    Row0026Part12.hi_sum,
    Row0026Part13.hi_sum,
    Row0026Part14.hi_sum,
    Row0026Part15.hi_sum,
    Row0026Part16.hi_sum,
    Row0026Part17.hi_sum,
    Row0026Part18.hi_sum,
    Row0026Part19.hi_sum,
    Row0026Part20.hi_sum,
    Row0026Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (25 : Fin 1000) = true := by
  have hlo : (rowAt (25 : Fin 1000).val).lo = 0x3c6bf572034173095b140e22b47d0e4df301ed4bb383150b7833aab5f066d883459b1e52bf99f432239bf76a434effa0fa56ae49236f9b7b553bd8c87e9e71edb83e60a871e980673608867f26f48e057783d567f2aefd27b2d599c372a24a0abadcfa1b9994194da311b1e189f0f090e6fd52ff459f1a5b142dbcc5387572f300fb1eb469684b14b4dd4e0b6eab9b2d0587cae0f9d32f5432ab5e5ce4af709cb133459102aa1c47c787839e54d461a8ed5e1be9dcdbd6eec0e757d3f4b78ce77de49821e4cf164d510b2388c57b07ac7fc6b06728a90a335179b483dcf42c17835f503fbbe9a7731dedb81aeed2243220d9cd408d0971577f9d729273b375e2da798ecd851f3050494e4ec220e2b9736dd59a897b575847ced775a54288c1b6a81d62d1c346e19fc5ac291affcebe25739954b1f441d0041c417794d5d56acf9f546c769e59890efc35bb7cc72fb2bc0998c6531ae5ffb7f96688045db4094821100dfb6582c7b9b318c603f3173b3f3fd2e4455bc82d92756f56e27072eab5c58ce3f1824a5f8c6a8bd7ddb437b47f1d553b6395b00744d00392eddb85839deacec24439867344af22608938cd197b7f := by decide +kernel
  have hden : bracketDen (focusAt (25 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x3c6bf572034173095b140e22b47d0e4df301ed4bb383150b7833aab5f066d883459b1e52bf99f432239bf76a434effa0fa56ae49236f9b7b553bd8c87e9e71edb83e60a871e980673608867f26f48e057783d567f2aefd27b2d599c372a24a0abadcfa1b9994194da311b1e189f0f090e6fd52ff459f1a5b142dbcc5387572f300fb1eb469684b14b4dd4e0b6eab9b2d0587cae0f9d32f5432ab5e5ce4af709cb133459102aa1c47c787839e54d461a8ed5e1be9dcdbd6eec0e757d3f4b78ce77de49821e4cf164d510b2388c57b07ac7fc6b06728a90a335179b483dcf42c17835f503fbbe9a7731dedb81aeed2243220d9cd408d0971577f9d729273b375e2da798ecd851f3050494e4ec220e2b9736dd59a897b575847ced775a54288c1b6a81d62d1c346e19fc5ac291affcebe25739954b1f441d0041c417794d5d56acf9f546c769e59890efc35bb7cc72fb2bc0998c6531ae5ffb7f96688045db4094821100dfb6582c7b9b318c603f3173b3f3fd2e4455bc82d92756f56e27072eab5c58ce3f1824a5f8c6a8bd7ddb437b47f1d553b6395b00744d00392eddb85839deacec24439867344af22608938cd197b7f : ℤ) + 5 = 0x3c6bf572034173095b140e22b47d0e4df301ed4bb383150b7833aab5f066d883459b1e52bf99f432239bf76a434effa0fa56ae49236f9b7b553bd8c87e9e71edb83e60a871e980673608867f26f48e057783d567f2aefd27b2d599c372a24a0abadcfa1b9994194da311b1e189f0f090e6fd52ff459f1a5b142dbcc5387572f300fb1eb469684b14b4dd4e0b6eab9b2d0587cae0f9d32f5432ab5e5ce4af709cb133459102aa1c47c787839e54d461a8ed5e1be9dcdbd6eec0e757d3f4b78ce77de49821e4cf164d510b2388c57b07ac7fc6b06728a90a335179b483dcf42c17835f503fbbe9a7731dedb81aeed2243220d9cd408d0971577f9d729273b375e2da798ecd851f3050494e4ec220e2b9736dd59a897b575847ced775a54288c1b6a81d62d1c346e19fc5ac291affcebe25739954b1f441d0041c417794d5d56acf9f546c769e59890efc35bb7cc72fb2bc0998c6531ae5ffb7f96688045db4094821100dfb6582c7b9b318c603f3173b3f3fd2e4455bc82d92756f56e27072eab5c58ce3f1824a5f8c6a8bd7ddb437b47f1d553b6395b00744d00392eddb85839deacec24439867344af22608938cd197b84 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0026 :
    betaHardy (catalogLo (25 : Fin 1000)) * betaHardy (catalogHi (25 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
