import Fujii.HardyHigh.Row0039Part00
import Fujii.HardyHigh.Row0039Part01
import Fujii.HardyHigh.Row0039Part02
import Fujii.HardyHigh.Row0039Part03
import Fujii.HardyHigh.Row0039Part04
import Fujii.HardyHigh.Row0039Part05
import Fujii.HardyHigh.Row0039Part06
import Fujii.HardyHigh.Row0039Part07
import Fujii.HardyHigh.Row0039Part08
import Fujii.HardyHigh.Row0039Part09
import Fujii.HardyHigh.Row0039Part10
import Fujii.HardyHigh.Row0039Part11
import Fujii.HardyHigh.Row0039Part12
import Fujii.HardyHigh.Row0039Part13
import Fujii.HardyHigh.Row0039Part14
import Fujii.HardyHigh.Row0039Part15
import Fujii.HardyHigh.Row0039Part16
import Fujii.HardyHigh.Row0039Part17
import Fujii.HardyHigh.Row0039Part18
import Fujii.HardyHigh.Row0039Part19
import Fujii.HardyHigh.Row0039Part20
import Fujii.HardyHigh.Row0039Part21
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
  ⟨highNodesPart00, Row0039Part00.lo⟩,
  ⟨highNodesPart01, Row0039Part01.lo⟩,
  ⟨highNodesPart02, Row0039Part02.lo⟩,
  ⟨highNodesPart03, Row0039Part03.lo⟩,
  ⟨highNodesPart04, Row0039Part04.lo⟩,
  ⟨highNodesPart05, Row0039Part05.lo⟩,
  ⟨highNodesPart06, Row0039Part06.lo⟩,
  ⟨highNodesPart07, Row0039Part07.lo⟩,
  ⟨highNodesPart08, Row0039Part08.lo⟩,
  ⟨highNodesPart09, Row0039Part09.lo⟩,
  ⟨highNodesPart10, Row0039Part10.lo⟩,
  ⟨highNodesPart11, Row0039Part11.lo⟩,
  ⟨highNodesPart12, Row0039Part12.lo⟩,
  ⟨highNodesPart13, Row0039Part13.lo⟩,
  ⟨highNodesPart14, Row0039Part14.lo⟩,
  ⟨highNodesPart15, Row0039Part15.lo⟩,
  ⟨highNodesPart16, Row0039Part16.lo⟩,
  ⟨highNodesPart17, Row0039Part17.lo⟩,
  ⟨highNodesPart18, Row0039Part18.lo⟩,
  ⟨highNodesPart19, Row0039Part19.lo⟩,
  ⟨highNodesPart20, Row0039Part20.lo⟩,
  ⟨highNodesPart21, Row0039Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x5136c588a8639def2d1be07d201a961e2b611b9970a611f909b27360852ca3bb42729f201f8f9b904d29d50c04a090cac15c35466cd24a39f88d6e088b1a4a81bfad2d692bb0936be4e92c530f99f012054a82b252d1c2917ebddf68ac245212dbdf799ad345e11f13cd7d3e819aa47ba4f35343f4f51336cbff61bd140c0c7ed33094c1edc32eb94ad51c0653d31db4058d94962be85633849c04389940f038acc2541259c9a10b38df13b1ca8ed8070709a9b6957454328dfd9b6cea09337760f7ab7d14db93134e329f339c20e86d0c2a70cabcdfd9fe9df9f75c359c6a24d527035be97643d3aeff09677425c8125fd74a290d3ceef66d36e8d40ad044330bcdd2f36ddaf3bb8427a407af3d7a0b764dd9106a7fb3f1d5d213aacd0d3ad1f289bc5ad9b153791f9f9086530050a122ec43047c914a08460b977b958d829e628b5018f921f59be55a2154a0788ced4ddaa11ea8547506aeb165c15e36806151b65901a54ad4ae61af4cb1fc8b094c259e808c364661b88292c4c99efd3ff2e69305fe49b896cfe2a1e0099584558e44bf0c6ab94e899ec827804a43f4f66513a900408df86b04949b20d1b61433f261 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0039Part00.lo_sum,
    Row0039Part01.lo_sum,
    Row0039Part02.lo_sum,
    Row0039Part03.lo_sum,
    Row0039Part04.lo_sum,
    Row0039Part05.lo_sum,
    Row0039Part06.lo_sum,
    Row0039Part07.lo_sum,
    Row0039Part08.lo_sum,
    Row0039Part09.lo_sum,
    Row0039Part10.lo_sum,
    Row0039Part11.lo_sum,
    Row0039Part12.lo_sum,
    Row0039Part13.lo_sum,
    Row0039Part14.lo_sum,
    Row0039Part15.lo_sum,
    Row0039Part16.lo_sum,
    Row0039Part17.lo_sum,
    Row0039Part18.lo_sum,
    Row0039Part19.lo_sum,
    Row0039Part20.lo_sum,
    Row0039Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0039Part00.hi⟩,
  ⟨highNodesPart01, Row0039Part01.hi⟩,
  ⟨highNodesPart02, Row0039Part02.hi⟩,
  ⟨highNodesPart03, Row0039Part03.hi⟩,
  ⟨highNodesPart04, Row0039Part04.hi⟩,
  ⟨highNodesPart05, Row0039Part05.hi⟩,
  ⟨highNodesPart06, Row0039Part06.hi⟩,
  ⟨highNodesPart07, Row0039Part07.hi⟩,
  ⟨highNodesPart08, Row0039Part08.hi⟩,
  ⟨highNodesPart09, Row0039Part09.hi⟩,
  ⟨highNodesPart10, Row0039Part10.hi⟩,
  ⟨highNodesPart11, Row0039Part11.hi⟩,
  ⟨highNodesPart12, Row0039Part12.hi⟩,
  ⟨highNodesPart13, Row0039Part13.hi⟩,
  ⟨highNodesPart14, Row0039Part14.hi⟩,
  ⟨highNodesPart15, Row0039Part15.hi⟩,
  ⟨highNodesPart16, Row0039Part16.hi⟩,
  ⟨highNodesPart17, Row0039Part17.hi⟩,
  ⟨highNodesPart18, Row0039Part18.hi⟩,
  ⟨highNodesPart19, Row0039Part19.hi⟩,
  ⟨highNodesPart20, Row0039Part20.hi⟩,
  ⟨highNodesPart21, Row0039Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x5136c588a8639def2d1be07d201a961e2b611b9970a611f909b27360852ca3bb42729f201f8f9b904d29d50c04a090cac15c35466cd24a39f88d6e088b1a4a81bfad2d692bb0936be4e92c530f99f012054a82b252d1c2917ebddf68ac245212dbdf799ad345e11f13cd7d3e819aa47ba4f35343f4f51336cbff61bd140c0c7ed33094c1edc32eb94ad51c0653d31db4058d94962be85633849c04389940f038acc2541259c9a10b38df13b1ca8ed8070709a9b6957454328dfd9b6cea09337760f7ab7d14db93134e329f339c20e86d0c2a70cabcdfd9fe9df9f75c359c6a24d527035be97643d3aeff09677425c8125fd74a290d3ceef66d36e8d40ad044330bcdd2f36ddaf3bb8427a407af3d7a0b764dd9106a7fb3f1d5d213aacd0d3ad1f289bc5ad9b153791f9f9086530050a122ec43047c914a08460b977b958d829e628b5018f921f59be55a2154a0788ced4ddaa11ea8547506aeb165c15e36806151b65901a54ad4ae61af4cb1fc8b094c259e808c364661b88292c4c99efd3ff2e69305fe49b896cfe2a1e0099584558e44bf0c6ab94e899ec827804a43f4f66513a900408df86b04949b20d1b61433f266 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0039Part00.hi_sum,
    Row0039Part01.hi_sum,
    Row0039Part02.hi_sum,
    Row0039Part03.hi_sum,
    Row0039Part04.hi_sum,
    Row0039Part05.hi_sum,
    Row0039Part06.hi_sum,
    Row0039Part07.hi_sum,
    Row0039Part08.hi_sum,
    Row0039Part09.hi_sum,
    Row0039Part10.hi_sum,
    Row0039Part11.hi_sum,
    Row0039Part12.hi_sum,
    Row0039Part13.hi_sum,
    Row0039Part14.hi_sum,
    Row0039Part15.hi_sum,
    Row0039Part16.hi_sum,
    Row0039Part17.hi_sum,
    Row0039Part18.hi_sum,
    Row0039Part19.hi_sum,
    Row0039Part20.hi_sum,
    Row0039Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (38 : Fin 1000) = true := by
  have hlo : (rowAt (38 : Fin 1000).val).lo = 0x5136c588a8639def2d1be07d201a961e2b611b9970a611f909b27360852ca3bb42729f201f8f9b904d29d50c04a090cac15c35466cd24a39f88d6e088b1a4a81bfad2d692bb0936be4e92c530f99f012054a82b252d1c2917ebddf68ac245212dbdf799ad345e11f13cd7d3e819aa47ba4f35343f4f51336cbff61bd140c0c7ed33094c1edc32eb94ad51c0653d31db4058d94962be85633849c04389940f038acc2541259c9a10b38df13b1ca8ed8070709a9b6957454328dfd9b6cea09337760f7ab7d14db93134e329f339c20e86d0c2a70cabcdfd9fe9df9f75c359c6a24d527035be97643d3aeff09677425c8125fd74a290d3ceef66d36e8d40ad044330bcdd2f36ddaf3bb8427a407af3d7a0b764dd9106a7fb3f1d5d213aacd0d3ad1f289bc5ad9b153791f9f9086530050a122ec43047c914a08460b977b958d829e628b5018f921f59be55a2154a0788ced4ddaa11ea8547506aeb165c15e36806151b65901a54ad4ae61af4cb1fc8b094c259e808c364661b88292c4c99efd3ff2e69305fe49b896cfe2a1e0099584558e44bf0c6ab94e899ec827804a43f4f66513a900408df86b04949b20d1b61433f261 := by decide +kernel
  have hden : bracketDen (focusAt (38 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x5136c588a8639def2d1be07d201a961e2b611b9970a611f909b27360852ca3bb42729f201f8f9b904d29d50c04a090cac15c35466cd24a39f88d6e088b1a4a81bfad2d692bb0936be4e92c530f99f012054a82b252d1c2917ebddf68ac245212dbdf799ad345e11f13cd7d3e819aa47ba4f35343f4f51336cbff61bd140c0c7ed33094c1edc32eb94ad51c0653d31db4058d94962be85633849c04389940f038acc2541259c9a10b38df13b1ca8ed8070709a9b6957454328dfd9b6cea09337760f7ab7d14db93134e329f339c20e86d0c2a70cabcdfd9fe9df9f75c359c6a24d527035be97643d3aeff09677425c8125fd74a290d3ceef66d36e8d40ad044330bcdd2f36ddaf3bb8427a407af3d7a0b764dd9106a7fb3f1d5d213aacd0d3ad1f289bc5ad9b153791f9f9086530050a122ec43047c914a08460b977b958d829e628b5018f921f59be55a2154a0788ced4ddaa11ea8547506aeb165c15e36806151b65901a54ad4ae61af4cb1fc8b094c259e808c364661b88292c4c99efd3ff2e69305fe49b896cfe2a1e0099584558e44bf0c6ab94e899ec827804a43f4f66513a900408df86b04949b20d1b61433f261 : ℤ) + 5 = 0x5136c588a8639def2d1be07d201a961e2b611b9970a611f909b27360852ca3bb42729f201f8f9b904d29d50c04a090cac15c35466cd24a39f88d6e088b1a4a81bfad2d692bb0936be4e92c530f99f012054a82b252d1c2917ebddf68ac245212dbdf799ad345e11f13cd7d3e819aa47ba4f35343f4f51336cbff61bd140c0c7ed33094c1edc32eb94ad51c0653d31db4058d94962be85633849c04389940f038acc2541259c9a10b38df13b1ca8ed8070709a9b6957454328dfd9b6cea09337760f7ab7d14db93134e329f339c20e86d0c2a70cabcdfd9fe9df9f75c359c6a24d527035be97643d3aeff09677425c8125fd74a290d3ceef66d36e8d40ad044330bcdd2f36ddaf3bb8427a407af3d7a0b764dd9106a7fb3f1d5d213aacd0d3ad1f289bc5ad9b153791f9f9086530050a122ec43047c914a08460b977b958d829e628b5018f921f59be55a2154a0788ced4ddaa11ea8547506aeb165c15e36806151b65901a54ad4ae61af4cb1fc8b094c259e808c364661b88292c4c99efd3ff2e69305fe49b896cfe2a1e0099584558e44bf0c6ab94e899ec827804a43f4f66513a900408df86b04949b20d1b61433f266 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0039 :
    betaHardy (catalogLo (38 : Fin 1000)) * betaHardy (catalogHi (38 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
