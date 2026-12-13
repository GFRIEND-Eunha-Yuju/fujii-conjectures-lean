import Fujii.HardyHigh.Row0048Part00
import Fujii.HardyHigh.Row0048Part01
import Fujii.HardyHigh.Row0048Part02
import Fujii.HardyHigh.Row0048Part03
import Fujii.HardyHigh.Row0048Part04
import Fujii.HardyHigh.Row0048Part05
import Fujii.HardyHigh.Row0048Part06
import Fujii.HardyHigh.Row0048Part07
import Fujii.HardyHigh.Row0048Part08
import Fujii.HardyHigh.Row0048Part09
import Fujii.HardyHigh.Row0048Part10
import Fujii.HardyHigh.Row0048Part11
import Fujii.HardyHigh.Row0048Part12
import Fujii.HardyHigh.Row0048Part13
import Fujii.HardyHigh.Row0048Part14
import Fujii.HardyHigh.Row0048Part15
import Fujii.HardyHigh.Row0048Part16
import Fujii.HardyHigh.Row0048Part17
import Fujii.HardyHigh.Row0048Part18
import Fujii.HardyHigh.Row0048Part19
import Fujii.HardyHigh.Row0048Part20
import Fujii.HardyHigh.Row0048Part21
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
  ⟨highNodesPart00, Row0048Part00.lo⟩,
  ⟨highNodesPart01, Row0048Part01.lo⟩,
  ⟨highNodesPart02, Row0048Part02.lo⟩,
  ⟨highNodesPart03, Row0048Part03.lo⟩,
  ⟨highNodesPart04, Row0048Part04.lo⟩,
  ⟨highNodesPart05, Row0048Part05.lo⟩,
  ⟨highNodesPart06, Row0048Part06.lo⟩,
  ⟨highNodesPart07, Row0048Part07.lo⟩,
  ⟨highNodesPart08, Row0048Part08.lo⟩,
  ⟨highNodesPart09, Row0048Part09.lo⟩,
  ⟨highNodesPart10, Row0048Part10.lo⟩,
  ⟨highNodesPart11, Row0048Part11.lo⟩,
  ⟨highNodesPart12, Row0048Part12.lo⟩,
  ⟨highNodesPart13, Row0048Part13.lo⟩,
  ⟨highNodesPart14, Row0048Part14.lo⟩,
  ⟨highNodesPart15, Row0048Part15.lo⟩,
  ⟨highNodesPart16, Row0048Part16.lo⟩,
  ⟨highNodesPart17, Row0048Part17.lo⟩,
  ⟨highNodesPart18, Row0048Part18.lo⟩,
  ⟨highNodesPart19, Row0048Part19.lo⟩,
  ⟨highNodesPart20, Row0048Part20.lo⟩,
  ⟨highNodesPart21, Row0048Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6022d1a0a3bd0be1727aa44259dd0d4e599f12ae081f73ae1b82a01387b1187d5cdfbd97ec1a3b4f5c988ba6237c29c7f9ea4cc62fe47632d02ab1ba1dc2afc8a6e286c96fc05209cad61e61634244672aa3b3aaa4dd0dce5bbe3145fb85e1213622c3907182ab6523d3e537c3aec2e8880a86b0641acab17145bc278f0292fb18391e7c5519103aead9294cfbcfcda43e875f5925d79682e6eaa03614ec4d371d28ea6cd6d10cd6db1f37efaa8826431f75a5b0318a5dd498b33c1595c30a2c7cebc5a34148321a1a7062ea4d52e3fd7fdc077154ff1b99c35c4e07cfc043400477ab29a6897ebcaa0dc152178fcac8fe0150b151034891b19100f7296c782be6f0b18301335e1aedbaac8ab833dc4fa5451f56a5ad9fb9867be24e8f7a1bb8779d267c3aa68054e65b8e5ca13c2a2afa8687edb7dfce4f41ddfd9c296c92c383489cc25746797c3c1ddd86958d445b98249c9713bab5d31410b6ed21f5fff1d36fe660079b2795d58b708589dd8feab29152df04af902049165bff116bb4d6ad3ea7ca620303fe1b8226905f8d79b35f31f9667a6fccb4032a121b633c939b5c7133f5d0235087cf63592629d182368e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0048Part00.lo_sum,
    Row0048Part01.lo_sum,
    Row0048Part02.lo_sum,
    Row0048Part03.lo_sum,
    Row0048Part04.lo_sum,
    Row0048Part05.lo_sum,
    Row0048Part06.lo_sum,
    Row0048Part07.lo_sum,
    Row0048Part08.lo_sum,
    Row0048Part09.lo_sum,
    Row0048Part10.lo_sum,
    Row0048Part11.lo_sum,
    Row0048Part12.lo_sum,
    Row0048Part13.lo_sum,
    Row0048Part14.lo_sum,
    Row0048Part15.lo_sum,
    Row0048Part16.lo_sum,
    Row0048Part17.lo_sum,
    Row0048Part18.lo_sum,
    Row0048Part19.lo_sum,
    Row0048Part20.lo_sum,
    Row0048Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0048Part00.hi⟩,
  ⟨highNodesPart01, Row0048Part01.hi⟩,
  ⟨highNodesPart02, Row0048Part02.hi⟩,
  ⟨highNodesPart03, Row0048Part03.hi⟩,
  ⟨highNodesPart04, Row0048Part04.hi⟩,
  ⟨highNodesPart05, Row0048Part05.hi⟩,
  ⟨highNodesPart06, Row0048Part06.hi⟩,
  ⟨highNodesPart07, Row0048Part07.hi⟩,
  ⟨highNodesPart08, Row0048Part08.hi⟩,
  ⟨highNodesPart09, Row0048Part09.hi⟩,
  ⟨highNodesPart10, Row0048Part10.hi⟩,
  ⟨highNodesPart11, Row0048Part11.hi⟩,
  ⟨highNodesPart12, Row0048Part12.hi⟩,
  ⟨highNodesPart13, Row0048Part13.hi⟩,
  ⟨highNodesPart14, Row0048Part14.hi⟩,
  ⟨highNodesPart15, Row0048Part15.hi⟩,
  ⟨highNodesPart16, Row0048Part16.hi⟩,
  ⟨highNodesPart17, Row0048Part17.hi⟩,
  ⟨highNodesPart18, Row0048Part18.hi⟩,
  ⟨highNodesPart19, Row0048Part19.hi⟩,
  ⟨highNodesPart20, Row0048Part20.hi⟩,
  ⟨highNodesPart21, Row0048Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6022d1a0a3bd0be1727aa44259dd0d4e599f12ae081f73ae1b82a01387b1187d5cdfbd97ec1a3b4f5c988ba6237c29c7f9ea4cc62fe47632d02ab1ba1dc2afc8a6e286c96fc05209cad61e61634244672aa3b3aaa4dd0dce5bbe3145fb85e1213622c3907182ab6523d3e537c3aec2e8880a86b0641acab17145bc278f0292fb18391e7c5519103aead9294cfbcfcda43e875f5925d79682e6eaa03614ec4d371d28ea6cd6d10cd6db1f37efaa8826431f75a5b0318a5dd498b33c1595c30a2c7cebc5a34148321a1a7062ea4d52e3fd7fdc077154ff1b99c35c4e07cfc043400477ab29a6897ebcaa0dc152178fcac8fe0150b151034891b19100f7296c782be6f0b18301335e1aedbaac8ab833dc4fa5451f56a5ad9fb9867be24e8f7a1bb8779d267c3aa68054e65b8e5ca13c2a2afa8687edb7dfce4f41ddfd9c296c92c383489cc25746797c3c1ddd86958d445b98249c9713bab5d31410b6ed21f5fff1d36fe660079b2795d58b708589dd8feab29152df04af902049165bff116bb4d6ad3ea7ca620303fe1b8226905f8d79b35f31f9667a6fccb4032a121b633c939b5c7133f5d0235087cf63592629d1823693 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0048Part00.hi_sum,
    Row0048Part01.hi_sum,
    Row0048Part02.hi_sum,
    Row0048Part03.hi_sum,
    Row0048Part04.hi_sum,
    Row0048Part05.hi_sum,
    Row0048Part06.hi_sum,
    Row0048Part07.hi_sum,
    Row0048Part08.hi_sum,
    Row0048Part09.hi_sum,
    Row0048Part10.hi_sum,
    Row0048Part11.hi_sum,
    Row0048Part12.hi_sum,
    Row0048Part13.hi_sum,
    Row0048Part14.hi_sum,
    Row0048Part15.hi_sum,
    Row0048Part16.hi_sum,
    Row0048Part17.hi_sum,
    Row0048Part18.hi_sum,
    Row0048Part19.hi_sum,
    Row0048Part20.hi_sum,
    Row0048Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (47 : Fin 1000) = true := by
  have hlo : (rowAt (47 : Fin 1000).val).lo = 0x6022d1a0a3bd0be1727aa44259dd0d4e599f12ae081f73ae1b82a01387b1187d5cdfbd97ec1a3b4f5c988ba6237c29c7f9ea4cc62fe47632d02ab1ba1dc2afc8a6e286c96fc05209cad61e61634244672aa3b3aaa4dd0dce5bbe3145fb85e1213622c3907182ab6523d3e537c3aec2e8880a86b0641acab17145bc278f0292fb18391e7c5519103aead9294cfbcfcda43e875f5925d79682e6eaa03614ec4d371d28ea6cd6d10cd6db1f37efaa8826431f75a5b0318a5dd498b33c1595c30a2c7cebc5a34148321a1a7062ea4d52e3fd7fdc077154ff1b99c35c4e07cfc043400477ab29a6897ebcaa0dc152178fcac8fe0150b151034891b19100f7296c782be6f0b18301335e1aedbaac8ab833dc4fa5451f56a5ad9fb9867be24e8f7a1bb8779d267c3aa68054e65b8e5ca13c2a2afa8687edb7dfce4f41ddfd9c296c92c383489cc25746797c3c1ddd86958d445b98249c9713bab5d31410b6ed21f5fff1d36fe660079b2795d58b708589dd8feab29152df04af902049165bff116bb4d6ad3ea7ca620303fe1b8226905f8d79b35f31f9667a6fccb4032a121b633c939b5c7133f5d0235087cf63592629d182368e := by decide +kernel
  have hden : bracketDen (focusAt (47 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6022d1a0a3bd0be1727aa44259dd0d4e599f12ae081f73ae1b82a01387b1187d5cdfbd97ec1a3b4f5c988ba6237c29c7f9ea4cc62fe47632d02ab1ba1dc2afc8a6e286c96fc05209cad61e61634244672aa3b3aaa4dd0dce5bbe3145fb85e1213622c3907182ab6523d3e537c3aec2e8880a86b0641acab17145bc278f0292fb18391e7c5519103aead9294cfbcfcda43e875f5925d79682e6eaa03614ec4d371d28ea6cd6d10cd6db1f37efaa8826431f75a5b0318a5dd498b33c1595c30a2c7cebc5a34148321a1a7062ea4d52e3fd7fdc077154ff1b99c35c4e07cfc043400477ab29a6897ebcaa0dc152178fcac8fe0150b151034891b19100f7296c782be6f0b18301335e1aedbaac8ab833dc4fa5451f56a5ad9fb9867be24e8f7a1bb8779d267c3aa68054e65b8e5ca13c2a2afa8687edb7dfce4f41ddfd9c296c92c383489cc25746797c3c1ddd86958d445b98249c9713bab5d31410b6ed21f5fff1d36fe660079b2795d58b708589dd8feab29152df04af902049165bff116bb4d6ad3ea7ca620303fe1b8226905f8d79b35f31f9667a6fccb4032a121b633c939b5c7133f5d0235087cf63592629d182368e : ℤ) + 5 = 0x6022d1a0a3bd0be1727aa44259dd0d4e599f12ae081f73ae1b82a01387b1187d5cdfbd97ec1a3b4f5c988ba6237c29c7f9ea4cc62fe47632d02ab1ba1dc2afc8a6e286c96fc05209cad61e61634244672aa3b3aaa4dd0dce5bbe3145fb85e1213622c3907182ab6523d3e537c3aec2e8880a86b0641acab17145bc278f0292fb18391e7c5519103aead9294cfbcfcda43e875f5925d79682e6eaa03614ec4d371d28ea6cd6d10cd6db1f37efaa8826431f75a5b0318a5dd498b33c1595c30a2c7cebc5a34148321a1a7062ea4d52e3fd7fdc077154ff1b99c35c4e07cfc043400477ab29a6897ebcaa0dc152178fcac8fe0150b151034891b19100f7296c782be6f0b18301335e1aedbaac8ab833dc4fa5451f56a5ad9fb9867be24e8f7a1bb8779d267c3aa68054e65b8e5ca13c2a2afa8687edb7dfce4f41ddfd9c296c92c383489cc25746797c3c1ddd86958d445b98249c9713bab5d31410b6ed21f5fff1d36fe660079b2795d58b708589dd8feab29152df04af902049165bff116bb4d6ad3ea7ca620303fe1b8226905f8d79b35f31f9667a6fccb4032a121b633c939b5c7133f5d0235087cf63592629d1823693 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0048 :
    betaHardy (catalogLo (47 : Fin 1000)) * betaHardy (catalogHi (47 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
