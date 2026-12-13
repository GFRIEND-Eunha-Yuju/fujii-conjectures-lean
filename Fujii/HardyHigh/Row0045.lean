import Fujii.HardyHigh.Row0045Part00
import Fujii.HardyHigh.Row0045Part01
import Fujii.HardyHigh.Row0045Part02
import Fujii.HardyHigh.Row0045Part03
import Fujii.HardyHigh.Row0045Part04
import Fujii.HardyHigh.Row0045Part05
import Fujii.HardyHigh.Row0045Part06
import Fujii.HardyHigh.Row0045Part07
import Fujii.HardyHigh.Row0045Part08
import Fujii.HardyHigh.Row0045Part09
import Fujii.HardyHigh.Row0045Part10
import Fujii.HardyHigh.Row0045Part11
import Fujii.HardyHigh.Row0045Part12
import Fujii.HardyHigh.Row0045Part13
import Fujii.HardyHigh.Row0045Part14
import Fujii.HardyHigh.Row0045Part15
import Fujii.HardyHigh.Row0045Part16
import Fujii.HardyHigh.Row0045Part17
import Fujii.HardyHigh.Row0045Part18
import Fujii.HardyHigh.Row0045Part19
import Fujii.HardyHigh.Row0045Part20
import Fujii.HardyHigh.Row0045Part21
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
  ⟨highNodesPart00, Row0045Part00.lo⟩,
  ⟨highNodesPart01, Row0045Part01.lo⟩,
  ⟨highNodesPart02, Row0045Part02.lo⟩,
  ⟨highNodesPart03, Row0045Part03.lo⟩,
  ⟨highNodesPart04, Row0045Part04.lo⟩,
  ⟨highNodesPart05, Row0045Part05.lo⟩,
  ⟨highNodesPart06, Row0045Part06.lo⟩,
  ⟨highNodesPart07, Row0045Part07.lo⟩,
  ⟨highNodesPart08, Row0045Part08.lo⟩,
  ⟨highNodesPart09, Row0045Part09.lo⟩,
  ⟨highNodesPart10, Row0045Part10.lo⟩,
  ⟨highNodesPart11, Row0045Part11.lo⟩,
  ⟨highNodesPart12, Row0045Part12.lo⟩,
  ⟨highNodesPart13, Row0045Part13.lo⟩,
  ⟨highNodesPart14, Row0045Part14.lo⟩,
  ⟨highNodesPart15, Row0045Part15.lo⟩,
  ⟨highNodesPart16, Row0045Part16.lo⟩,
  ⟨highNodesPart17, Row0045Part17.lo⟩,
  ⟨highNodesPart18, Row0045Part18.lo⟩,
  ⟨highNodesPart19, Row0045Part19.lo⟩,
  ⟨highNodesPart20, Row0045Part20.lo⟩,
  ⟨highNodesPart21, Row0045Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x5b5986306f699b0e128f194d7c6ef9584d7efa637579d3fa469df120b035052cdbe0df2de3e71ca8d9fa56edb03917b1e8f4d9551584feaf5be61d722eac21886dbc1387963e255a2a1b0bed4141496b03bbdfdb6346e65c2b9f84ecc8f84ffed5151762067278a11c9722c3dec3e72660802097ee3001168dfebf0ec69f88deac4404e4c87306aac9d191777fe70e54f71cf9fd89c60971051a741776fe3584a799b9c35bbb76b2bbbee593b7f111d8a4403b2a14cc3cd936cb7f426314de746d6d390b3c5c1408fc806ba09e1edb11a4aa1235191630f7439d804e4fe9613e7d1acdbda08369a76f9bfa54dc8c4c07d014ba2e0861d2768f91cc1cdfb1fb4ac57f39441a143756d1fdd646a478a73ed6d458e44806b051d136b12b1f3288056fcca80026b19696e3608144767ad9ed5385df96a5682431354d17b090dcc90d4547599c217d5df7ebd341ff5c0333351bedee0886be719c7c5b5f71a503e32711b4f6b58419134033557e39c91c39b2d9706541f9babfdab296cd9448cd8839f84a3929a4a7ac694b52c1f358caa50ef24ac2ad63491463893af14b9e73d81863a4d3c78814768617e5f620d190e8edda (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0045Part00.lo_sum,
    Row0045Part01.lo_sum,
    Row0045Part02.lo_sum,
    Row0045Part03.lo_sum,
    Row0045Part04.lo_sum,
    Row0045Part05.lo_sum,
    Row0045Part06.lo_sum,
    Row0045Part07.lo_sum,
    Row0045Part08.lo_sum,
    Row0045Part09.lo_sum,
    Row0045Part10.lo_sum,
    Row0045Part11.lo_sum,
    Row0045Part12.lo_sum,
    Row0045Part13.lo_sum,
    Row0045Part14.lo_sum,
    Row0045Part15.lo_sum,
    Row0045Part16.lo_sum,
    Row0045Part17.lo_sum,
    Row0045Part18.lo_sum,
    Row0045Part19.lo_sum,
    Row0045Part20.lo_sum,
    Row0045Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0045Part00.hi⟩,
  ⟨highNodesPart01, Row0045Part01.hi⟩,
  ⟨highNodesPart02, Row0045Part02.hi⟩,
  ⟨highNodesPart03, Row0045Part03.hi⟩,
  ⟨highNodesPart04, Row0045Part04.hi⟩,
  ⟨highNodesPart05, Row0045Part05.hi⟩,
  ⟨highNodesPart06, Row0045Part06.hi⟩,
  ⟨highNodesPart07, Row0045Part07.hi⟩,
  ⟨highNodesPart08, Row0045Part08.hi⟩,
  ⟨highNodesPart09, Row0045Part09.hi⟩,
  ⟨highNodesPart10, Row0045Part10.hi⟩,
  ⟨highNodesPart11, Row0045Part11.hi⟩,
  ⟨highNodesPart12, Row0045Part12.hi⟩,
  ⟨highNodesPart13, Row0045Part13.hi⟩,
  ⟨highNodesPart14, Row0045Part14.hi⟩,
  ⟨highNodesPart15, Row0045Part15.hi⟩,
  ⟨highNodesPart16, Row0045Part16.hi⟩,
  ⟨highNodesPart17, Row0045Part17.hi⟩,
  ⟨highNodesPart18, Row0045Part18.hi⟩,
  ⟨highNodesPart19, Row0045Part19.hi⟩,
  ⟨highNodesPart20, Row0045Part20.hi⟩,
  ⟨highNodesPart21, Row0045Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x5b5986306f699b0e128f194d7c6ef9584d7efa637579d3fa469df120b035052cdbe0df2de3e71ca8d9fa56edb03917b1e8f4d9551584feaf5be61d722eac21886dbc1387963e255a2a1b0bed4141496b03bbdfdb6346e65c2b9f84ecc8f84ffed5151762067278a11c9722c3dec3e72660802097ee3001168dfebf0ec69f88deac4404e4c87306aac9d191777fe70e54f71cf9fd89c60971051a741776fe3584a799b9c35bbb76b2bbbee593b7f111d8a4403b2a14cc3cd936cb7f426314de746d6d390b3c5c1408fc806ba09e1edb11a4aa1235191630f7439d804e4fe9613e7d1acdbda08369a76f9bfa54dc8c4c07d014ba2e0861d2768f91cc1cdfb1fb4ac57f39441a143756d1fdd646a478a73ed6d458e44806b051d136b12b1f3288056fcca80026b19696e3608144767ad9ed5385df96a5682431354d17b090dcc90d4547599c217d5df7ebd341ff5c0333351bedee0886be719c7c5b5f71a503e32711b4f6b58419134033557e39c91c39b2d9706541f9babfdab296cd9448cd8839f84a3929a4a7ac694b52c1f358caa50ef24ac2ad63491463893af14b9e73d81863a4d3c78814768617e5f620d190e8eddf (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0045Part00.hi_sum,
    Row0045Part01.hi_sum,
    Row0045Part02.hi_sum,
    Row0045Part03.hi_sum,
    Row0045Part04.hi_sum,
    Row0045Part05.hi_sum,
    Row0045Part06.hi_sum,
    Row0045Part07.hi_sum,
    Row0045Part08.hi_sum,
    Row0045Part09.hi_sum,
    Row0045Part10.hi_sum,
    Row0045Part11.hi_sum,
    Row0045Part12.hi_sum,
    Row0045Part13.hi_sum,
    Row0045Part14.hi_sum,
    Row0045Part15.hi_sum,
    Row0045Part16.hi_sum,
    Row0045Part17.hi_sum,
    Row0045Part18.hi_sum,
    Row0045Part19.hi_sum,
    Row0045Part20.hi_sum,
    Row0045Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (44 : Fin 1000) = true := by
  have hlo : (rowAt (44 : Fin 1000).val).lo = 0x5b5986306f699b0e128f194d7c6ef9584d7efa637579d3fa469df120b035052cdbe0df2de3e71ca8d9fa56edb03917b1e8f4d9551584feaf5be61d722eac21886dbc1387963e255a2a1b0bed4141496b03bbdfdb6346e65c2b9f84ecc8f84ffed5151762067278a11c9722c3dec3e72660802097ee3001168dfebf0ec69f88deac4404e4c87306aac9d191777fe70e54f71cf9fd89c60971051a741776fe3584a799b9c35bbb76b2bbbee593b7f111d8a4403b2a14cc3cd936cb7f426314de746d6d390b3c5c1408fc806ba09e1edb11a4aa1235191630f7439d804e4fe9613e7d1acdbda08369a76f9bfa54dc8c4c07d014ba2e0861d2768f91cc1cdfb1fb4ac57f39441a143756d1fdd646a478a73ed6d458e44806b051d136b12b1f3288056fcca80026b19696e3608144767ad9ed5385df96a5682431354d17b090dcc90d4547599c217d5df7ebd341ff5c0333351bedee0886be719c7c5b5f71a503e32711b4f6b58419134033557e39c91c39b2d9706541f9babfdab296cd9448cd8839f84a3929a4a7ac694b52c1f358caa50ef24ac2ad63491463893af14b9e73d81863a4d3c78814768617e5f620d190e8edda := by decide +kernel
  have hden : bracketDen (focusAt (44 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x5b5986306f699b0e128f194d7c6ef9584d7efa637579d3fa469df120b035052cdbe0df2de3e71ca8d9fa56edb03917b1e8f4d9551584feaf5be61d722eac21886dbc1387963e255a2a1b0bed4141496b03bbdfdb6346e65c2b9f84ecc8f84ffed5151762067278a11c9722c3dec3e72660802097ee3001168dfebf0ec69f88deac4404e4c87306aac9d191777fe70e54f71cf9fd89c60971051a741776fe3584a799b9c35bbb76b2bbbee593b7f111d8a4403b2a14cc3cd936cb7f426314de746d6d390b3c5c1408fc806ba09e1edb11a4aa1235191630f7439d804e4fe9613e7d1acdbda08369a76f9bfa54dc8c4c07d014ba2e0861d2768f91cc1cdfb1fb4ac57f39441a143756d1fdd646a478a73ed6d458e44806b051d136b12b1f3288056fcca80026b19696e3608144767ad9ed5385df96a5682431354d17b090dcc90d4547599c217d5df7ebd341ff5c0333351bedee0886be719c7c5b5f71a503e32711b4f6b58419134033557e39c91c39b2d9706541f9babfdab296cd9448cd8839f84a3929a4a7ac694b52c1f358caa50ef24ac2ad63491463893af14b9e73d81863a4d3c78814768617e5f620d190e8edda : ℤ) + 5 = 0x5b5986306f699b0e128f194d7c6ef9584d7efa637579d3fa469df120b035052cdbe0df2de3e71ca8d9fa56edb03917b1e8f4d9551584feaf5be61d722eac21886dbc1387963e255a2a1b0bed4141496b03bbdfdb6346e65c2b9f84ecc8f84ffed5151762067278a11c9722c3dec3e72660802097ee3001168dfebf0ec69f88deac4404e4c87306aac9d191777fe70e54f71cf9fd89c60971051a741776fe3584a799b9c35bbb76b2bbbee593b7f111d8a4403b2a14cc3cd936cb7f426314de746d6d390b3c5c1408fc806ba09e1edb11a4aa1235191630f7439d804e4fe9613e7d1acdbda08369a76f9bfa54dc8c4c07d014ba2e0861d2768f91cc1cdfb1fb4ac57f39441a143756d1fdd646a478a73ed6d458e44806b051d136b12b1f3288056fcca80026b19696e3608144767ad9ed5385df96a5682431354d17b090dcc90d4547599c217d5df7ebd341ff5c0333351bedee0886be719c7c5b5f71a503e32711b4f6b58419134033557e39c91c39b2d9706541f9babfdab296cd9448cd8839f84a3929a4a7ac694b52c1f358caa50ef24ac2ad63491463893af14b9e73d81863a4d3c78814768617e5f620d190e8eddf by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0045 :
    betaHardy (catalogLo (44 : Fin 1000)) * betaHardy (catalogHi (44 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
