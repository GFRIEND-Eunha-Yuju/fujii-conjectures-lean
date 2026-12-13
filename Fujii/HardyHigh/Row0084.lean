import Fujii.HardyHigh.Row0084Part00
import Fujii.HardyHigh.Row0084Part01
import Fujii.HardyHigh.Row0084Part02
import Fujii.HardyHigh.Row0084Part03
import Fujii.HardyHigh.Row0084Part04
import Fujii.HardyHigh.Row0084Part05
import Fujii.HardyHigh.Row0084Part06
import Fujii.HardyHigh.Row0084Part07
import Fujii.HardyHigh.Row0084Part08
import Fujii.HardyHigh.Row0084Part09
import Fujii.HardyHigh.Row0084Part10
import Fujii.HardyHigh.Row0084Part11
import Fujii.HardyHigh.Row0084Part12
import Fujii.HardyHigh.Row0084Part13
import Fujii.HardyHigh.Row0084Part14
import Fujii.HardyHigh.Row0084Part15
import Fujii.HardyHigh.Row0084Part16
import Fujii.HardyHigh.Row0084Part17
import Fujii.HardyHigh.Row0084Part18
import Fujii.HardyHigh.Row0084Part19
import Fujii.HardyHigh.Row0084Part20
import Fujii.HardyHigh.Row0084Part21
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
  ⟨highNodesPart00, Row0084Part00.lo⟩,
  ⟨highNodesPart01, Row0084Part01.lo⟩,
  ⟨highNodesPart02, Row0084Part02.lo⟩,
  ⟨highNodesPart03, Row0084Part03.lo⟩,
  ⟨highNodesPart04, Row0084Part04.lo⟩,
  ⟨highNodesPart05, Row0084Part05.lo⟩,
  ⟨highNodesPart06, Row0084Part06.lo⟩,
  ⟨highNodesPart07, Row0084Part07.lo⟩,
  ⟨highNodesPart08, Row0084Part08.lo⟩,
  ⟨highNodesPart09, Row0084Part09.lo⟩,
  ⟨highNodesPart10, Row0084Part10.lo⟩,
  ⟨highNodesPart11, Row0084Part11.lo⟩,
  ⟨highNodesPart12, Row0084Part12.lo⟩,
  ⟨highNodesPart13, Row0084Part13.lo⟩,
  ⟨highNodesPart14, Row0084Part14.lo⟩,
  ⟨highNodesPart15, Row0084Part15.lo⟩,
  ⟨highNodesPart16, Row0084Part16.lo⟩,
  ⟨highNodesPart17, Row0084Part17.lo⟩,
  ⟨highNodesPart18, Row0084Part18.lo⟩,
  ⟨highNodesPart19, Row0084Part19.lo⟩,
  ⟨highNodesPart20, Row0084Part20.lo⟩,
  ⟨highNodesPart21, Row0084Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x93ef3d694b6bde0f139353e8796ed6f579d778ab051d97114e1ead4262694758edd0635b99f033963126bec0878e540749772ecad9f241be6fe253fdabd492272e3ee14a22116a79512ad24006dcbdb75676366ca2701da3d8851257801bd06a980599206d65d9ce588102d15f952b7ec9ce31c4c94ac6b7795bb4cb810dc21a4e9950566a87d67e41df14312b57721135179fdf6ec66beacf535ec0b5c4b31de61a165842ef5582c8e31064bc3968af1a52ac6c51d5cc83364f8e803ed5a848d9b6bb2f5ac07e75006fab083a79303c0b180b84ebb63f712920cf6c6066074878bd5994b37d35bfe595978dee105691bc3820eed85ceb8a7867844607f1a4a39f437e4cb2bca02aeda8e108998ae7162e38e3b82e1a7886e60f9b184fab5d5c2b89a2f01c9c91c7f4666e3c877e6af7b951e8b12ed0cd8bcc14480f4262604b8d0f7073c1b5fb7123779973bab2297f5172966bc5e3e6328bdbc01f9cef5642bcde5857901f9887efd1f8c23b5f5481ac23b2b143c3347ae32c73fa9ae5a83de693396169c4035c9198cddff0a5201f7ffc2c1745eeadc834d827064eeca150dbeb993ab1c7f95a7710fd717a5d23e719 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0084Part00.lo_sum,
    Row0084Part01.lo_sum,
    Row0084Part02.lo_sum,
    Row0084Part03.lo_sum,
    Row0084Part04.lo_sum,
    Row0084Part05.lo_sum,
    Row0084Part06.lo_sum,
    Row0084Part07.lo_sum,
    Row0084Part08.lo_sum,
    Row0084Part09.lo_sum,
    Row0084Part10.lo_sum,
    Row0084Part11.lo_sum,
    Row0084Part12.lo_sum,
    Row0084Part13.lo_sum,
    Row0084Part14.lo_sum,
    Row0084Part15.lo_sum,
    Row0084Part16.lo_sum,
    Row0084Part17.lo_sum,
    Row0084Part18.lo_sum,
    Row0084Part19.lo_sum,
    Row0084Part20.lo_sum,
    Row0084Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0084Part00.hi⟩,
  ⟨highNodesPart01, Row0084Part01.hi⟩,
  ⟨highNodesPart02, Row0084Part02.hi⟩,
  ⟨highNodesPart03, Row0084Part03.hi⟩,
  ⟨highNodesPart04, Row0084Part04.hi⟩,
  ⟨highNodesPart05, Row0084Part05.hi⟩,
  ⟨highNodesPart06, Row0084Part06.hi⟩,
  ⟨highNodesPart07, Row0084Part07.hi⟩,
  ⟨highNodesPart08, Row0084Part08.hi⟩,
  ⟨highNodesPart09, Row0084Part09.hi⟩,
  ⟨highNodesPart10, Row0084Part10.hi⟩,
  ⟨highNodesPart11, Row0084Part11.hi⟩,
  ⟨highNodesPart12, Row0084Part12.hi⟩,
  ⟨highNodesPart13, Row0084Part13.hi⟩,
  ⟨highNodesPart14, Row0084Part14.hi⟩,
  ⟨highNodesPart15, Row0084Part15.hi⟩,
  ⟨highNodesPart16, Row0084Part16.hi⟩,
  ⟨highNodesPart17, Row0084Part17.hi⟩,
  ⟨highNodesPart18, Row0084Part18.hi⟩,
  ⟨highNodesPart19, Row0084Part19.hi⟩,
  ⟨highNodesPart20, Row0084Part20.hi⟩,
  ⟨highNodesPart21, Row0084Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x93ef3d694b6bde0f139353e8796ed6f579d778ab051d97114e1ead4262694758edd0635b99f033963126bec0878e540749772ecad9f241be6fe253fdabd492272e3ee14a22116a79512ad24006dcbdb75676366ca2701da3d8851257801bd06a980599206d65d9ce588102d15f952b7ec9ce31c4c94ac6b7795bb4cb810dc21a4e9950566a87d67e41df14312b57721135179fdf6ec66beacf535ec0b5c4b31de61a165842ef5582c8e31064bc3968af1a52ac6c51d5cc83364f8e803ed5a848d9b6bb2f5ac07e75006fab083a79303c0b180b84ebb63f712920cf6c6066074878bd5994b37d35bfe595978dee105691bc3820eed85ceb8a7867844607f1a4a39f437e4cb2bca02aeda8e108998ae7162e38e3b82e1a7886e60f9b184fab5d5c2b89a2f01c9c91c7f4666e3c877e6af7b951e8b12ed0cd8bcc14480f4262604b8d0f7073c1b5fb7123779973bab2297f5172966bc5e3e6328bdbc01f9cef5642bcde5857901f9887efd1f8c23b5f5481ac23b2b143c3347ae32c73fa9ae5a83de693396169c4035c9198cddff0a5201f7ffc2c1745eeadc834d827064eeca150dbeb993ab1c7f95a7710fd717a5d23e71e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0084Part00.hi_sum,
    Row0084Part01.hi_sum,
    Row0084Part02.hi_sum,
    Row0084Part03.hi_sum,
    Row0084Part04.hi_sum,
    Row0084Part05.hi_sum,
    Row0084Part06.hi_sum,
    Row0084Part07.hi_sum,
    Row0084Part08.hi_sum,
    Row0084Part09.hi_sum,
    Row0084Part10.hi_sum,
    Row0084Part11.hi_sum,
    Row0084Part12.hi_sum,
    Row0084Part13.hi_sum,
    Row0084Part14.hi_sum,
    Row0084Part15.hi_sum,
    Row0084Part16.hi_sum,
    Row0084Part17.hi_sum,
    Row0084Part18.hi_sum,
    Row0084Part19.hi_sum,
    Row0084Part20.hi_sum,
    Row0084Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (83 : Fin 1000) = true := by
  have hlo : (rowAt (83 : Fin 1000).val).lo = 0x93ef3d694b6bde0f139353e8796ed6f579d778ab051d97114e1ead4262694758edd0635b99f033963126bec0878e540749772ecad9f241be6fe253fdabd492272e3ee14a22116a79512ad24006dcbdb75676366ca2701da3d8851257801bd06a980599206d65d9ce588102d15f952b7ec9ce31c4c94ac6b7795bb4cb810dc21a4e9950566a87d67e41df14312b57721135179fdf6ec66beacf535ec0b5c4b31de61a165842ef5582c8e31064bc3968af1a52ac6c51d5cc83364f8e803ed5a848d9b6bb2f5ac07e75006fab083a79303c0b180b84ebb63f712920cf6c6066074878bd5994b37d35bfe595978dee105691bc3820eed85ceb8a7867844607f1a4a39f437e4cb2bca02aeda8e108998ae7162e38e3b82e1a7886e60f9b184fab5d5c2b89a2f01c9c91c7f4666e3c877e6af7b951e8b12ed0cd8bcc14480f4262604b8d0f7073c1b5fb7123779973bab2297f5172966bc5e3e6328bdbc01f9cef5642bcde5857901f9887efd1f8c23b5f5481ac23b2b143c3347ae32c73fa9ae5a83de693396169c4035c9198cddff0a5201f7ffc2c1745eeadc834d827064eeca150dbeb993ab1c7f95a7710fd717a5d23e719 := by decide +kernel
  have hden : bracketDen (focusAt (83 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x93ef3d694b6bde0f139353e8796ed6f579d778ab051d97114e1ead4262694758edd0635b99f033963126bec0878e540749772ecad9f241be6fe253fdabd492272e3ee14a22116a79512ad24006dcbdb75676366ca2701da3d8851257801bd06a980599206d65d9ce588102d15f952b7ec9ce31c4c94ac6b7795bb4cb810dc21a4e9950566a87d67e41df14312b57721135179fdf6ec66beacf535ec0b5c4b31de61a165842ef5582c8e31064bc3968af1a52ac6c51d5cc83364f8e803ed5a848d9b6bb2f5ac07e75006fab083a79303c0b180b84ebb63f712920cf6c6066074878bd5994b37d35bfe595978dee105691bc3820eed85ceb8a7867844607f1a4a39f437e4cb2bca02aeda8e108998ae7162e38e3b82e1a7886e60f9b184fab5d5c2b89a2f01c9c91c7f4666e3c877e6af7b951e8b12ed0cd8bcc14480f4262604b8d0f7073c1b5fb7123779973bab2297f5172966bc5e3e6328bdbc01f9cef5642bcde5857901f9887efd1f8c23b5f5481ac23b2b143c3347ae32c73fa9ae5a83de693396169c4035c9198cddff0a5201f7ffc2c1745eeadc834d827064eeca150dbeb993ab1c7f95a7710fd717a5d23e719 : ℤ) + 5 = 0x93ef3d694b6bde0f139353e8796ed6f579d778ab051d97114e1ead4262694758edd0635b99f033963126bec0878e540749772ecad9f241be6fe253fdabd492272e3ee14a22116a79512ad24006dcbdb75676366ca2701da3d8851257801bd06a980599206d65d9ce588102d15f952b7ec9ce31c4c94ac6b7795bb4cb810dc21a4e9950566a87d67e41df14312b57721135179fdf6ec66beacf535ec0b5c4b31de61a165842ef5582c8e31064bc3968af1a52ac6c51d5cc83364f8e803ed5a848d9b6bb2f5ac07e75006fab083a79303c0b180b84ebb63f712920cf6c6066074878bd5994b37d35bfe595978dee105691bc3820eed85ceb8a7867844607f1a4a39f437e4cb2bca02aeda8e108998ae7162e38e3b82e1a7886e60f9b184fab5d5c2b89a2f01c9c91c7f4666e3c877e6af7b951e8b12ed0cd8bcc14480f4262604b8d0f7073c1b5fb7123779973bab2297f5172966bc5e3e6328bdbc01f9cef5642bcde5857901f9887efd1f8c23b5f5481ac23b2b143c3347ae32c73fa9ae5a83de693396169c4035c9198cddff0a5201f7ffc2c1745eeadc834d827064eeca150dbeb993ab1c7f95a7710fd717a5d23e71e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0084 :
    betaHardy (catalogLo (83 : Fin 1000)) * betaHardy (catalogHi (83 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
