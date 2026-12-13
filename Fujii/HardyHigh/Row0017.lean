import Fujii.HardyHigh.Row0017Part00
import Fujii.HardyHigh.Row0017Part01
import Fujii.HardyHigh.Row0017Part02
import Fujii.HardyHigh.Row0017Part03
import Fujii.HardyHigh.Row0017Part04
import Fujii.HardyHigh.Row0017Part05
import Fujii.HardyHigh.Row0017Part06
import Fujii.HardyHigh.Row0017Part07
import Fujii.HardyHigh.Row0017Part08
import Fujii.HardyHigh.Row0017Part09
import Fujii.HardyHigh.Row0017Part10
import Fujii.HardyHigh.Row0017Part11
import Fujii.HardyHigh.Row0017Part12
import Fujii.HardyHigh.Row0017Part13
import Fujii.HardyHigh.Row0017Part14
import Fujii.HardyHigh.Row0017Part15
import Fujii.HardyHigh.Row0017Part16
import Fujii.HardyHigh.Row0017Part17
import Fujii.HardyHigh.Row0017Part18
import Fujii.HardyHigh.Row0017Part19
import Fujii.HardyHigh.Row0017Part20
import Fujii.HardyHigh.Row0017Part21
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
  ⟨highNodesPart00, Row0017Part00.lo⟩,
  ⟨highNodesPart01, Row0017Part01.lo⟩,
  ⟨highNodesPart02, Row0017Part02.lo⟩,
  ⟨highNodesPart03, Row0017Part03.lo⟩,
  ⟨highNodesPart04, Row0017Part04.lo⟩,
  ⟨highNodesPart05, Row0017Part05.lo⟩,
  ⟨highNodesPart06, Row0017Part06.lo⟩,
  ⟨highNodesPart07, Row0017Part07.lo⟩,
  ⟨highNodesPart08, Row0017Part08.lo⟩,
  ⟨highNodesPart09, Row0017Part09.lo⟩,
  ⟨highNodesPart10, Row0017Part10.lo⟩,
  ⟨highNodesPart11, Row0017Part11.lo⟩,
  ⟨highNodesPart12, Row0017Part12.lo⟩,
  ⟨highNodesPart13, Row0017Part13.lo⟩,
  ⟨highNodesPart14, Row0017Part14.lo⟩,
  ⟨highNodesPart15, Row0017Part15.lo⟩,
  ⟨highNodesPart16, Row0017Part16.lo⟩,
  ⟨highNodesPart17, Row0017Part17.lo⟩,
  ⟨highNodesPart18, Row0017Part18.lo⟩,
  ⟨highNodesPart19, Row0017Part19.lo⟩,
  ⟨highNodesPart20, Row0017Part20.lo⟩,
  ⟨highNodesPart21, Row0017Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x2c9e2e1bc172066d8f6db24e4e1bbe2153a09ef6db7d8a7184a73cfe6ab5efe1f9d852773e14a4fed8d5bd34ea22a0682525afdbfa4eadcf62687e5ccdaace29bc4f3f2a0c52e411dbada1204cb2f06e41459df7d0eba47d611306b8c9618408b642760619ce0ed6b8d335f18f890e5c7b39a23f029f98aa349ed4a9c7d3cdd71d221584d5b64edca72b02064212b66e23114a104c15df6475a0f3a061ab155ccdae596eeb276a27283f006152d99563a4be1d8fef5b58ddcac4b42d293446907d53bf2dad5202c0eaa1cec828c45c0ca4790e5be3b700f3459f71b8f58972d114029a2dc37c01b5c88dc09737fd282b06f62deb55961a13f7b941d7d287df024b469e1c69e6b7c6faaec0c63863d873e1ca988bdf36c6642d064a1918569292d5419cdf4d38dbf0f9e119fd06d48394261a28a447a3ff2f8a28d0a90fd11d21fb65f2e1c0c36d4405e58bf81c8aa276faea26c2733ca318332280cdd9aee8c1a130f940e760e64c10f0195f0d407d17f1b0be1350ca8a682edcad8f88336be6aa1e88a95c21a5d1b44add07a40527b8feb8718413bb47a6ae2202d755cf533e76dc97c031e850c900a8dc7863ebc9e5ff (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0017Part00.lo_sum,
    Row0017Part01.lo_sum,
    Row0017Part02.lo_sum,
    Row0017Part03.lo_sum,
    Row0017Part04.lo_sum,
    Row0017Part05.lo_sum,
    Row0017Part06.lo_sum,
    Row0017Part07.lo_sum,
    Row0017Part08.lo_sum,
    Row0017Part09.lo_sum,
    Row0017Part10.lo_sum,
    Row0017Part11.lo_sum,
    Row0017Part12.lo_sum,
    Row0017Part13.lo_sum,
    Row0017Part14.lo_sum,
    Row0017Part15.lo_sum,
    Row0017Part16.lo_sum,
    Row0017Part17.lo_sum,
    Row0017Part18.lo_sum,
    Row0017Part19.lo_sum,
    Row0017Part20.lo_sum,
    Row0017Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0017Part00.hi⟩,
  ⟨highNodesPart01, Row0017Part01.hi⟩,
  ⟨highNodesPart02, Row0017Part02.hi⟩,
  ⟨highNodesPart03, Row0017Part03.hi⟩,
  ⟨highNodesPart04, Row0017Part04.hi⟩,
  ⟨highNodesPart05, Row0017Part05.hi⟩,
  ⟨highNodesPart06, Row0017Part06.hi⟩,
  ⟨highNodesPart07, Row0017Part07.hi⟩,
  ⟨highNodesPart08, Row0017Part08.hi⟩,
  ⟨highNodesPart09, Row0017Part09.hi⟩,
  ⟨highNodesPart10, Row0017Part10.hi⟩,
  ⟨highNodesPart11, Row0017Part11.hi⟩,
  ⟨highNodesPart12, Row0017Part12.hi⟩,
  ⟨highNodesPart13, Row0017Part13.hi⟩,
  ⟨highNodesPart14, Row0017Part14.hi⟩,
  ⟨highNodesPart15, Row0017Part15.hi⟩,
  ⟨highNodesPart16, Row0017Part16.hi⟩,
  ⟨highNodesPart17, Row0017Part17.hi⟩,
  ⟨highNodesPart18, Row0017Part18.hi⟩,
  ⟨highNodesPart19, Row0017Part19.hi⟩,
  ⟨highNodesPart20, Row0017Part20.hi⟩,
  ⟨highNodesPart21, Row0017Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x2c9e2e1bc172066d8f6db24e4e1bbe2153a09ef6db7d8a7184a73cfe6ab5efe1f9d852773e14a4fed8d5bd34ea22a0682525afdbfa4eadcf62687e5ccdaace29bc4f3f2a0c52e411dbada1204cb2f06e41459df7d0eba47d611306b8c9618408b642760619ce0ed6b8d335f18f890e5c7b39a23f029f98aa349ed4a9c7d3cdd71d221584d5b64edca72b02064212b66e23114a104c15df6475a0f3a061ab155ccdae596eeb276a27283f006152d99563a4be1d8fef5b58ddcac4b42d293446907d53bf2dad5202c0eaa1cec828c45c0ca4790e5be3b700f3459f71b8f58972d114029a2dc37c01b5c88dc09737fd282b06f62deb55961a13f7b941d7d287df024b469e1c69e6b7c6faaec0c63863d873e1ca988bdf36c6642d064a1918569292d5419cdf4d38dbf0f9e119fd06d48394261a28a447a3ff2f8a28d0a90fd11d21fb65f2e1c0c36d4405e58bf81c8aa276faea26c2733ca318332280cdd9aee8c1a130f940e760e64c10f0195f0d407d17f1b0be1350ca8a682edcad8f88336be6aa1e88a95c21a5d1b44add07a40527b8feb8718413bb47a6ae2202d755cf533e76dc97c031e850c900a8dc7863ebc9e604 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0017Part00.hi_sum,
    Row0017Part01.hi_sum,
    Row0017Part02.hi_sum,
    Row0017Part03.hi_sum,
    Row0017Part04.hi_sum,
    Row0017Part05.hi_sum,
    Row0017Part06.hi_sum,
    Row0017Part07.hi_sum,
    Row0017Part08.hi_sum,
    Row0017Part09.hi_sum,
    Row0017Part10.hi_sum,
    Row0017Part11.hi_sum,
    Row0017Part12.hi_sum,
    Row0017Part13.hi_sum,
    Row0017Part14.hi_sum,
    Row0017Part15.hi_sum,
    Row0017Part16.hi_sum,
    Row0017Part17.hi_sum,
    Row0017Part18.hi_sum,
    Row0017Part19.hi_sum,
    Row0017Part20.hi_sum,
    Row0017Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (16 : Fin 1000) = true := by
  have hlo : (rowAt (16 : Fin 1000).val).lo = 0x2c9e2e1bc172066d8f6db24e4e1bbe2153a09ef6db7d8a7184a73cfe6ab5efe1f9d852773e14a4fed8d5bd34ea22a0682525afdbfa4eadcf62687e5ccdaace29bc4f3f2a0c52e411dbada1204cb2f06e41459df7d0eba47d611306b8c9618408b642760619ce0ed6b8d335f18f890e5c7b39a23f029f98aa349ed4a9c7d3cdd71d221584d5b64edca72b02064212b66e23114a104c15df6475a0f3a061ab155ccdae596eeb276a27283f006152d99563a4be1d8fef5b58ddcac4b42d293446907d53bf2dad5202c0eaa1cec828c45c0ca4790e5be3b700f3459f71b8f58972d114029a2dc37c01b5c88dc09737fd282b06f62deb55961a13f7b941d7d287df024b469e1c69e6b7c6faaec0c63863d873e1ca988bdf36c6642d064a1918569292d5419cdf4d38dbf0f9e119fd06d48394261a28a447a3ff2f8a28d0a90fd11d21fb65f2e1c0c36d4405e58bf81c8aa276faea26c2733ca318332280cdd9aee8c1a130f940e760e64c10f0195f0d407d17f1b0be1350ca8a682edcad8f88336be6aa1e88a95c21a5d1b44add07a40527b8feb8718413bb47a6ae2202d755cf533e76dc97c031e850c900a8dc7863ebc9e5ff := by decide +kernel
  have hden : bracketDen (focusAt (16 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x2c9e2e1bc172066d8f6db24e4e1bbe2153a09ef6db7d8a7184a73cfe6ab5efe1f9d852773e14a4fed8d5bd34ea22a0682525afdbfa4eadcf62687e5ccdaace29bc4f3f2a0c52e411dbada1204cb2f06e41459df7d0eba47d611306b8c9618408b642760619ce0ed6b8d335f18f890e5c7b39a23f029f98aa349ed4a9c7d3cdd71d221584d5b64edca72b02064212b66e23114a104c15df6475a0f3a061ab155ccdae596eeb276a27283f006152d99563a4be1d8fef5b58ddcac4b42d293446907d53bf2dad5202c0eaa1cec828c45c0ca4790e5be3b700f3459f71b8f58972d114029a2dc37c01b5c88dc09737fd282b06f62deb55961a13f7b941d7d287df024b469e1c69e6b7c6faaec0c63863d873e1ca988bdf36c6642d064a1918569292d5419cdf4d38dbf0f9e119fd06d48394261a28a447a3ff2f8a28d0a90fd11d21fb65f2e1c0c36d4405e58bf81c8aa276faea26c2733ca318332280cdd9aee8c1a130f940e760e64c10f0195f0d407d17f1b0be1350ca8a682edcad8f88336be6aa1e88a95c21a5d1b44add07a40527b8feb8718413bb47a6ae2202d755cf533e76dc97c031e850c900a8dc7863ebc9e5ff : ℤ) + 5 = 0x2c9e2e1bc172066d8f6db24e4e1bbe2153a09ef6db7d8a7184a73cfe6ab5efe1f9d852773e14a4fed8d5bd34ea22a0682525afdbfa4eadcf62687e5ccdaace29bc4f3f2a0c52e411dbada1204cb2f06e41459df7d0eba47d611306b8c9618408b642760619ce0ed6b8d335f18f890e5c7b39a23f029f98aa349ed4a9c7d3cdd71d221584d5b64edca72b02064212b66e23114a104c15df6475a0f3a061ab155ccdae596eeb276a27283f006152d99563a4be1d8fef5b58ddcac4b42d293446907d53bf2dad5202c0eaa1cec828c45c0ca4790e5be3b700f3459f71b8f58972d114029a2dc37c01b5c88dc09737fd282b06f62deb55961a13f7b941d7d287df024b469e1c69e6b7c6faaec0c63863d873e1ca988bdf36c6642d064a1918569292d5419cdf4d38dbf0f9e119fd06d48394261a28a447a3ff2f8a28d0a90fd11d21fb65f2e1c0c36d4405e58bf81c8aa276faea26c2733ca318332280cdd9aee8c1a130f940e760e64c10f0195f0d407d17f1b0be1350ca8a682edcad8f88336be6aa1e88a95c21a5d1b44add07a40527b8feb8718413bb47a6ae2202d755cf533e76dc97c031e850c900a8dc7863ebc9e604 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0017 :
    betaHardy (catalogLo (16 : Fin 1000)) * betaHardy (catalogHi (16 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
