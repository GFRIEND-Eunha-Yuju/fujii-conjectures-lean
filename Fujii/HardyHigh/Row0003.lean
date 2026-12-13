import Fujii.HardyHigh.Row0003Part00
import Fujii.HardyHigh.Row0003Part01
import Fujii.HardyHigh.Row0003Part02
import Fujii.HardyHigh.Row0003Part03
import Fujii.HardyHigh.Row0003Part04
import Fujii.HardyHigh.Row0003Part05
import Fujii.HardyHigh.Row0003Part06
import Fujii.HardyHigh.Row0003Part07
import Fujii.HardyHigh.Row0003Part08
import Fujii.HardyHigh.Row0003Part09
import Fujii.HardyHigh.Row0003Part10
import Fujii.HardyHigh.Row0003Part11
import Fujii.HardyHigh.Row0003Part12
import Fujii.HardyHigh.Row0003Part13
import Fujii.HardyHigh.Row0003Part14
import Fujii.HardyHigh.Row0003Part15
import Fujii.HardyHigh.Row0003Part16
import Fujii.HardyHigh.Row0003Part17
import Fujii.HardyHigh.Row0003Part18
import Fujii.HardyHigh.Row0003Part19
import Fujii.HardyHigh.Row0003Part20
import Fujii.HardyHigh.Row0003Part21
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
  ⟨highNodesPart00, Row0003Part00.lo⟩,
  ⟨highNodesPart01, Row0003Part01.lo⟩,
  ⟨highNodesPart02, Row0003Part02.lo⟩,
  ⟨highNodesPart03, Row0003Part03.lo⟩,
  ⟨highNodesPart04, Row0003Part04.lo⟩,
  ⟨highNodesPart05, Row0003Part05.lo⟩,
  ⟨highNodesPart06, Row0003Part06.lo⟩,
  ⟨highNodesPart07, Row0003Part07.lo⟩,
  ⟨highNodesPart08, Row0003Part08.lo⟩,
  ⟨highNodesPart09, Row0003Part09.lo⟩,
  ⟨highNodesPart10, Row0003Part10.lo⟩,
  ⟨highNodesPart11, Row0003Part11.lo⟩,
  ⟨highNodesPart12, Row0003Part12.lo⟩,
  ⟨highNodesPart13, Row0003Part13.lo⟩,
  ⟨highNodesPart14, Row0003Part14.lo⟩,
  ⟨highNodesPart15, Row0003Part15.lo⟩,
  ⟨highNodesPart16, Row0003Part16.lo⟩,
  ⟨highNodesPart17, Row0003Part17.lo⟩,
  ⟨highNodesPart18, Row0003Part18.lo⟩,
  ⟨highNodesPart19, Row0003Part19.lo⟩,
  ⟨highNodesPart20, Row0003Part20.lo⟩,
  ⟨highNodesPart21, Row0003Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xcfcf3fdc81fdc9c5f08fd88b999421c3eb6ecc9cfc98368252668752cac524128cf5e772be6cfd34d8356b0abfdca269a7c910df2d801f512476276755434e90a2943826b433cc09ef4eda424b4bd911f2286dfa2c297a1b623c3ecaa7e536476b356d0cb4ec3f40e8cba1666091ce8cdb41ff7ff872892c443f0d41a944b5e70a34a886f79032334470bf0fe915ad0617528907fde36d34c714dd4da9b976a88e7eca080c8ac64a486fb2bd085bcc2d61103667a1266f5348839edf3c5ff950a25ca09a7919d843d2f917de3d4b6be0c3392670e0438e645699c1c59bbdf16c404ce1f9907e4d359fad94b24369a11ddda4c4ff75274dc57af531a37238c9a562cdd6321b84b2951361f779b83c91d7c265002952e6679e67a56cc7ccb3d532bcd3bffff4245b5e38fbda1a86d85bcaeb905c5570cacdf29916dcbfba6cd22f7dbb281e28c05e6b01ca42129a5a750841f2b0a8b9126607b0033d37716a648017f4590dec0a7b2dd5397b3aa182b5cc2984442970251667314a8e57321f4f200ef68cab4d178882ccfa060333044a25ff2debea8ae7a739c3c26c75cc1c811d0bebd0f29e4fa129499ce781cc9aa4b12 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0003Part00.lo_sum,
    Row0003Part01.lo_sum,
    Row0003Part02.lo_sum,
    Row0003Part03.lo_sum,
    Row0003Part04.lo_sum,
    Row0003Part05.lo_sum,
    Row0003Part06.lo_sum,
    Row0003Part07.lo_sum,
    Row0003Part08.lo_sum,
    Row0003Part09.lo_sum,
    Row0003Part10.lo_sum,
    Row0003Part11.lo_sum,
    Row0003Part12.lo_sum,
    Row0003Part13.lo_sum,
    Row0003Part14.lo_sum,
    Row0003Part15.lo_sum,
    Row0003Part16.lo_sum,
    Row0003Part17.lo_sum,
    Row0003Part18.lo_sum,
    Row0003Part19.lo_sum,
    Row0003Part20.lo_sum,
    Row0003Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0003Part00.hi⟩,
  ⟨highNodesPart01, Row0003Part01.hi⟩,
  ⟨highNodesPart02, Row0003Part02.hi⟩,
  ⟨highNodesPart03, Row0003Part03.hi⟩,
  ⟨highNodesPart04, Row0003Part04.hi⟩,
  ⟨highNodesPart05, Row0003Part05.hi⟩,
  ⟨highNodesPart06, Row0003Part06.hi⟩,
  ⟨highNodesPart07, Row0003Part07.hi⟩,
  ⟨highNodesPart08, Row0003Part08.hi⟩,
  ⟨highNodesPart09, Row0003Part09.hi⟩,
  ⟨highNodesPart10, Row0003Part10.hi⟩,
  ⟨highNodesPart11, Row0003Part11.hi⟩,
  ⟨highNodesPart12, Row0003Part12.hi⟩,
  ⟨highNodesPart13, Row0003Part13.hi⟩,
  ⟨highNodesPart14, Row0003Part14.hi⟩,
  ⟨highNodesPart15, Row0003Part15.hi⟩,
  ⟨highNodesPart16, Row0003Part16.hi⟩,
  ⟨highNodesPart17, Row0003Part17.hi⟩,
  ⟨highNodesPart18, Row0003Part18.hi⟩,
  ⟨highNodesPart19, Row0003Part19.hi⟩,
  ⟨highNodesPart20, Row0003Part20.hi⟩,
  ⟨highNodesPart21, Row0003Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xcfcf3fdc81fdc9c5f08fd88b999421c3eb6ecc9cfc98368252668752cac524128cf5e772be6cfd34d8356b0abfdca269a7c910df2d801f512476276755434e90a2943826b433cc09ef4eda424b4bd911f2286dfa2c297a1b623c3ecaa7e536476b356d0cb4ec3f40e8cba1666091ce8cdb41ff7ff872892c443f0d41a944b5e70a34a886f79032334470bf0fe915ad0617528907fde36d34c714dd4da9b976a88e7eca080c8ac64a486fb2bd085bcc2d61103667a1266f5348839edf3c5ff950a25ca09a7919d843d2f917de3d4b6be0c3392670e0438e645699c1c59bbdf16c404ce1f9907e4d359fad94b24369a11ddda4c4ff75274dc57af531a37238c9a562cdd6321b84b2951361f779b83c91d7c265002952e6679e67a56cc7ccb3d532bcd3bffff4245b5e38fbda1a86d85bcaeb905c5570cacdf29916dcbfba6cd22f7dbb281e28c05e6b01ca42129a5a750841f2b0a8b9126607b0033d37716a648017f4590dec0a7b2dd5397b3aa182b5cc2984442970251667314a8e57321f4f200ef68cab4d178882ccfa060333044a25ff2debea8ae7a739c3c26c75cc1c811d0bebd0f29e4fa129499ce781cc9aa4b17 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0003Part00.hi_sum,
    Row0003Part01.hi_sum,
    Row0003Part02.hi_sum,
    Row0003Part03.hi_sum,
    Row0003Part04.hi_sum,
    Row0003Part05.hi_sum,
    Row0003Part06.hi_sum,
    Row0003Part07.hi_sum,
    Row0003Part08.hi_sum,
    Row0003Part09.hi_sum,
    Row0003Part10.hi_sum,
    Row0003Part11.hi_sum,
    Row0003Part12.hi_sum,
    Row0003Part13.hi_sum,
    Row0003Part14.hi_sum,
    Row0003Part15.hi_sum,
    Row0003Part16.hi_sum,
    Row0003Part17.hi_sum,
    Row0003Part18.hi_sum,
    Row0003Part19.hi_sum,
    Row0003Part20.hi_sum,
    Row0003Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (2 : Fin 1000) = true := by
  have hlo : (rowAt (2 : Fin 1000).val).lo = 0xcfcf3fdc81fdc9c5f08fd88b999421c3eb6ecc9cfc98368252668752cac524128cf5e772be6cfd34d8356b0abfdca269a7c910df2d801f512476276755434e90a2943826b433cc09ef4eda424b4bd911f2286dfa2c297a1b623c3ecaa7e536476b356d0cb4ec3f40e8cba1666091ce8cdb41ff7ff872892c443f0d41a944b5e70a34a886f79032334470bf0fe915ad0617528907fde36d34c714dd4da9b976a88e7eca080c8ac64a486fb2bd085bcc2d61103667a1266f5348839edf3c5ff950a25ca09a7919d843d2f917de3d4b6be0c3392670e0438e645699c1c59bbdf16c404ce1f9907e4d359fad94b24369a11ddda4c4ff75274dc57af531a37238c9a562cdd6321b84b2951361f779b83c91d7c265002952e6679e67a56cc7ccb3d532bcd3bffff4245b5e38fbda1a86d85bcaeb905c5570cacdf29916dcbfba6cd22f7dbb281e28c05e6b01ca42129a5a750841f2b0a8b9126607b0033d37716a648017f4590dec0a7b2dd5397b3aa182b5cc2984442970251667314a8e57321f4f200ef68cab4d178882ccfa060333044a25ff2debea8ae7a739c3c26c75cc1c811d0bebd0f29e4fa129499ce781cc9aa4b12 := by decide +kernel
  have hden : bracketDen (focusAt (2 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xcfcf3fdc81fdc9c5f08fd88b999421c3eb6ecc9cfc98368252668752cac524128cf5e772be6cfd34d8356b0abfdca269a7c910df2d801f512476276755434e90a2943826b433cc09ef4eda424b4bd911f2286dfa2c297a1b623c3ecaa7e536476b356d0cb4ec3f40e8cba1666091ce8cdb41ff7ff872892c443f0d41a944b5e70a34a886f79032334470bf0fe915ad0617528907fde36d34c714dd4da9b976a88e7eca080c8ac64a486fb2bd085bcc2d61103667a1266f5348839edf3c5ff950a25ca09a7919d843d2f917de3d4b6be0c3392670e0438e645699c1c59bbdf16c404ce1f9907e4d359fad94b24369a11ddda4c4ff75274dc57af531a37238c9a562cdd6321b84b2951361f779b83c91d7c265002952e6679e67a56cc7ccb3d532bcd3bffff4245b5e38fbda1a86d85bcaeb905c5570cacdf29916dcbfba6cd22f7dbb281e28c05e6b01ca42129a5a750841f2b0a8b9126607b0033d37716a648017f4590dec0a7b2dd5397b3aa182b5cc2984442970251667314a8e57321f4f200ef68cab4d178882ccfa060333044a25ff2debea8ae7a739c3c26c75cc1c811d0bebd0f29e4fa129499ce781cc9aa4b12 : ℤ) + 5 = 0xcfcf3fdc81fdc9c5f08fd88b999421c3eb6ecc9cfc98368252668752cac524128cf5e772be6cfd34d8356b0abfdca269a7c910df2d801f512476276755434e90a2943826b433cc09ef4eda424b4bd911f2286dfa2c297a1b623c3ecaa7e536476b356d0cb4ec3f40e8cba1666091ce8cdb41ff7ff872892c443f0d41a944b5e70a34a886f79032334470bf0fe915ad0617528907fde36d34c714dd4da9b976a88e7eca080c8ac64a486fb2bd085bcc2d61103667a1266f5348839edf3c5ff950a25ca09a7919d843d2f917de3d4b6be0c3392670e0438e645699c1c59bbdf16c404ce1f9907e4d359fad94b24369a11ddda4c4ff75274dc57af531a37238c9a562cdd6321b84b2951361f779b83c91d7c265002952e6679e67a56cc7ccb3d532bcd3bffff4245b5e38fbda1a86d85bcaeb905c5570cacdf29916dcbfba6cd22f7dbb281e28c05e6b01ca42129a5a750841f2b0a8b9126607b0033d37716a648017f4590dec0a7b2dd5397b3aa182b5cc2984442970251667314a8e57321f4f200ef68cab4d178882ccfa060333044a25ff2debea8ae7a739c3c26c75cc1c811d0bebd0f29e4fa129499ce781cc9aa4b17 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0003 :
    betaHardy (catalogLo (2 : Fin 1000)) * betaHardy (catalogHi (2 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
