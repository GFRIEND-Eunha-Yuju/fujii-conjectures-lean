import Fujii.HardyHigh.Row0074Part00
import Fujii.HardyHigh.Row0074Part01
import Fujii.HardyHigh.Row0074Part02
import Fujii.HardyHigh.Row0074Part03
import Fujii.HardyHigh.Row0074Part04
import Fujii.HardyHigh.Row0074Part05
import Fujii.HardyHigh.Row0074Part06
import Fujii.HardyHigh.Row0074Part07
import Fujii.HardyHigh.Row0074Part08
import Fujii.HardyHigh.Row0074Part09
import Fujii.HardyHigh.Row0074Part10
import Fujii.HardyHigh.Row0074Part11
import Fujii.HardyHigh.Row0074Part12
import Fujii.HardyHigh.Row0074Part13
import Fujii.HardyHigh.Row0074Part14
import Fujii.HardyHigh.Row0074Part15
import Fujii.HardyHigh.Row0074Part16
import Fujii.HardyHigh.Row0074Part17
import Fujii.HardyHigh.Row0074Part18
import Fujii.HardyHigh.Row0074Part19
import Fujii.HardyHigh.Row0074Part20
import Fujii.HardyHigh.Row0074Part21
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
  ⟨highNodesPart00, Row0074Part00.lo⟩,
  ⟨highNodesPart01, Row0074Part01.lo⟩,
  ⟨highNodesPart02, Row0074Part02.lo⟩,
  ⟨highNodesPart03, Row0074Part03.lo⟩,
  ⟨highNodesPart04, Row0074Part04.lo⟩,
  ⟨highNodesPart05, Row0074Part05.lo⟩,
  ⟨highNodesPart06, Row0074Part06.lo⟩,
  ⟨highNodesPart07, Row0074Part07.lo⟩,
  ⟨highNodesPart08, Row0074Part08.lo⟩,
  ⟨highNodesPart09, Row0074Part09.lo⟩,
  ⟨highNodesPart10, Row0074Part10.lo⟩,
  ⟨highNodesPart11, Row0074Part11.lo⟩,
  ⟨highNodesPart12, Row0074Part12.lo⟩,
  ⟨highNodesPart13, Row0074Part13.lo⟩,
  ⟨highNodesPart14, Row0074Part14.lo⟩,
  ⟨highNodesPart15, Row0074Part15.lo⟩,
  ⟨highNodesPart16, Row0074Part16.lo⟩,
  ⟨highNodesPart17, Row0074Part17.lo⟩,
  ⟨highNodesPart18, Row0074Part18.lo⟩,
  ⟨highNodesPart19, Row0074Part19.lo⟩,
  ⟨highNodesPart20, Row0074Part20.lo⟩,
  ⟨highNodesPart21, Row0074Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x85be82ad2a0fac6e1c8a069af1ffd3ccee41da085f58bd48cc5e587a4e37f8c5b1df52a2ee04c91beaa0793eb87c4f594bff7e789f1043e7190069924ab168ebeb1b235416c9c22691b7fd974b60ce7e3166a08695f4436d744c7eb57a578fc865c101da6bc15087f56525451ee4f9eeb67c1e95cb439f2674c220dfd3373a506df8ad4ed804d3d3c2ca2bcd546fffdec99827e9f074eac2d072db3e2457365b9d2df89b4273262a068aa130f7490e5bb4275743f6861bd41e3dcfd1a2da83b0eb68fda7ab1f2c9600d839f54b7220bba266dcacca5cf8e99442a6563a2fd7adac7f4b78bd8df8a47dba020b2f935c1051d32a916caefb3ca972c9b1c6ba183341ba89e55e17f8e79b61ab58dfcbe367f7e61eef3f516e1de84dcb2c30a2aa4a241925e96c437fb6a74e8d9d4ac8bfd392f9f3ddd7dd926b9fec6f3de2b1c03d5ccf91eec19b5e6e816af77485fb3a6cb2cf41386b04009a5712ec07a4e93c22b152cd348d34ca82c9c84481f56d397355a4f2f2399b68aed6c0ac224fc2527d8864b97f78d6cb052185f9e4a7ea6873c244c87133f97d6aeab4b4850fcd125677e9e2150563314c0b212bc9f654496b38 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0074Part00.lo_sum,
    Row0074Part01.lo_sum,
    Row0074Part02.lo_sum,
    Row0074Part03.lo_sum,
    Row0074Part04.lo_sum,
    Row0074Part05.lo_sum,
    Row0074Part06.lo_sum,
    Row0074Part07.lo_sum,
    Row0074Part08.lo_sum,
    Row0074Part09.lo_sum,
    Row0074Part10.lo_sum,
    Row0074Part11.lo_sum,
    Row0074Part12.lo_sum,
    Row0074Part13.lo_sum,
    Row0074Part14.lo_sum,
    Row0074Part15.lo_sum,
    Row0074Part16.lo_sum,
    Row0074Part17.lo_sum,
    Row0074Part18.lo_sum,
    Row0074Part19.lo_sum,
    Row0074Part20.lo_sum,
    Row0074Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0074Part00.hi⟩,
  ⟨highNodesPart01, Row0074Part01.hi⟩,
  ⟨highNodesPart02, Row0074Part02.hi⟩,
  ⟨highNodesPart03, Row0074Part03.hi⟩,
  ⟨highNodesPart04, Row0074Part04.hi⟩,
  ⟨highNodesPart05, Row0074Part05.hi⟩,
  ⟨highNodesPart06, Row0074Part06.hi⟩,
  ⟨highNodesPart07, Row0074Part07.hi⟩,
  ⟨highNodesPart08, Row0074Part08.hi⟩,
  ⟨highNodesPart09, Row0074Part09.hi⟩,
  ⟨highNodesPart10, Row0074Part10.hi⟩,
  ⟨highNodesPart11, Row0074Part11.hi⟩,
  ⟨highNodesPart12, Row0074Part12.hi⟩,
  ⟨highNodesPart13, Row0074Part13.hi⟩,
  ⟨highNodesPart14, Row0074Part14.hi⟩,
  ⟨highNodesPart15, Row0074Part15.hi⟩,
  ⟨highNodesPart16, Row0074Part16.hi⟩,
  ⟨highNodesPart17, Row0074Part17.hi⟩,
  ⟨highNodesPart18, Row0074Part18.hi⟩,
  ⟨highNodesPart19, Row0074Part19.hi⟩,
  ⟨highNodesPart20, Row0074Part20.hi⟩,
  ⟨highNodesPart21, Row0074Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x85be82ad2a0fac6e1c8a069af1ffd3ccee41da085f58bd48cc5e587a4e37f8c5b1df52a2ee04c91beaa0793eb87c4f594bff7e789f1043e7190069924ab168ebeb1b235416c9c22691b7fd974b60ce7e3166a08695f4436d744c7eb57a578fc865c101da6bc15087f56525451ee4f9eeb67c1e95cb439f2674c220dfd3373a506df8ad4ed804d3d3c2ca2bcd546fffdec99827e9f074eac2d072db3e2457365b9d2df89b4273262a068aa130f7490e5bb4275743f6861bd41e3dcfd1a2da83b0eb68fda7ab1f2c9600d839f54b7220bba266dcacca5cf8e99442a6563a2fd7adac7f4b78bd8df8a47dba020b2f935c1051d32a916caefb3ca972c9b1c6ba183341ba89e55e17f8e79b61ab58dfcbe367f7e61eef3f516e1de84dcb2c30a2aa4a241925e96c437fb6a74e8d9d4ac8bfd392f9f3ddd7dd926b9fec6f3de2b1c03d5ccf91eec19b5e6e816af77485fb3a6cb2cf41386b04009a5712ec07a4e93c22b152cd348d34ca82c9c84481f56d397355a4f2f2399b68aed6c0ac224fc2527d8864b97f78d6cb052185f9e4a7ea6873c244c87133f97d6aeab4b4850fcd125677e9e2150563314c0b212bc9f654496b3d (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0074Part00.hi_sum,
    Row0074Part01.hi_sum,
    Row0074Part02.hi_sum,
    Row0074Part03.hi_sum,
    Row0074Part04.hi_sum,
    Row0074Part05.hi_sum,
    Row0074Part06.hi_sum,
    Row0074Part07.hi_sum,
    Row0074Part08.hi_sum,
    Row0074Part09.hi_sum,
    Row0074Part10.hi_sum,
    Row0074Part11.hi_sum,
    Row0074Part12.hi_sum,
    Row0074Part13.hi_sum,
    Row0074Part14.hi_sum,
    Row0074Part15.hi_sum,
    Row0074Part16.hi_sum,
    Row0074Part17.hi_sum,
    Row0074Part18.hi_sum,
    Row0074Part19.hi_sum,
    Row0074Part20.hi_sum,
    Row0074Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (73 : Fin 1000) = true := by
  have hlo : (rowAt (73 : Fin 1000).val).lo = 0x85be82ad2a0fac6e1c8a069af1ffd3ccee41da085f58bd48cc5e587a4e37f8c5b1df52a2ee04c91beaa0793eb87c4f594bff7e789f1043e7190069924ab168ebeb1b235416c9c22691b7fd974b60ce7e3166a08695f4436d744c7eb57a578fc865c101da6bc15087f56525451ee4f9eeb67c1e95cb439f2674c220dfd3373a506df8ad4ed804d3d3c2ca2bcd546fffdec99827e9f074eac2d072db3e2457365b9d2df89b4273262a068aa130f7490e5bb4275743f6861bd41e3dcfd1a2da83b0eb68fda7ab1f2c9600d839f54b7220bba266dcacca5cf8e99442a6563a2fd7adac7f4b78bd8df8a47dba020b2f935c1051d32a916caefb3ca972c9b1c6ba183341ba89e55e17f8e79b61ab58dfcbe367f7e61eef3f516e1de84dcb2c30a2aa4a241925e96c437fb6a74e8d9d4ac8bfd392f9f3ddd7dd926b9fec6f3de2b1c03d5ccf91eec19b5e6e816af77485fb3a6cb2cf41386b04009a5712ec07a4e93c22b152cd348d34ca82c9c84481f56d397355a4f2f2399b68aed6c0ac224fc2527d8864b97f78d6cb052185f9e4a7ea6873c244c87133f97d6aeab4b4850fcd125677e9e2150563314c0b212bc9f654496b38 := by decide +kernel
  have hden : bracketDen (focusAt (73 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x85be82ad2a0fac6e1c8a069af1ffd3ccee41da085f58bd48cc5e587a4e37f8c5b1df52a2ee04c91beaa0793eb87c4f594bff7e789f1043e7190069924ab168ebeb1b235416c9c22691b7fd974b60ce7e3166a08695f4436d744c7eb57a578fc865c101da6bc15087f56525451ee4f9eeb67c1e95cb439f2674c220dfd3373a506df8ad4ed804d3d3c2ca2bcd546fffdec99827e9f074eac2d072db3e2457365b9d2df89b4273262a068aa130f7490e5bb4275743f6861bd41e3dcfd1a2da83b0eb68fda7ab1f2c9600d839f54b7220bba266dcacca5cf8e99442a6563a2fd7adac7f4b78bd8df8a47dba020b2f935c1051d32a916caefb3ca972c9b1c6ba183341ba89e55e17f8e79b61ab58dfcbe367f7e61eef3f516e1de84dcb2c30a2aa4a241925e96c437fb6a74e8d9d4ac8bfd392f9f3ddd7dd926b9fec6f3de2b1c03d5ccf91eec19b5e6e816af77485fb3a6cb2cf41386b04009a5712ec07a4e93c22b152cd348d34ca82c9c84481f56d397355a4f2f2399b68aed6c0ac224fc2527d8864b97f78d6cb052185f9e4a7ea6873c244c87133f97d6aeab4b4850fcd125677e9e2150563314c0b212bc9f654496b38 : ℤ) + 5 = 0x85be82ad2a0fac6e1c8a069af1ffd3ccee41da085f58bd48cc5e587a4e37f8c5b1df52a2ee04c91beaa0793eb87c4f594bff7e789f1043e7190069924ab168ebeb1b235416c9c22691b7fd974b60ce7e3166a08695f4436d744c7eb57a578fc865c101da6bc15087f56525451ee4f9eeb67c1e95cb439f2674c220dfd3373a506df8ad4ed804d3d3c2ca2bcd546fffdec99827e9f074eac2d072db3e2457365b9d2df89b4273262a068aa130f7490e5bb4275743f6861bd41e3dcfd1a2da83b0eb68fda7ab1f2c9600d839f54b7220bba266dcacca5cf8e99442a6563a2fd7adac7f4b78bd8df8a47dba020b2f935c1051d32a916caefb3ca972c9b1c6ba183341ba89e55e17f8e79b61ab58dfcbe367f7e61eef3f516e1de84dcb2c30a2aa4a241925e96c437fb6a74e8d9d4ac8bfd392f9f3ddd7dd926b9fec6f3de2b1c03d5ccf91eec19b5e6e816af77485fb3a6cb2cf41386b04009a5712ec07a4e93c22b152cd348d34ca82c9c84481f56d397355a4f2f2399b68aed6c0ac224fc2527d8864b97f78d6cb052185f9e4a7ea6873c244c87133f97d6aeab4b4850fcd125677e9e2150563314c0b212bc9f654496b3d by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0074 :
    betaHardy (catalogLo (73 : Fin 1000)) * betaHardy (catalogHi (73 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
