import Fujii.HardyHigh.Row0097Part00
import Fujii.HardyHigh.Row0097Part01
import Fujii.HardyHigh.Row0097Part02
import Fujii.HardyHigh.Row0097Part03
import Fujii.HardyHigh.Row0097Part04
import Fujii.HardyHigh.Row0097Part05
import Fujii.HardyHigh.Row0097Part06
import Fujii.HardyHigh.Row0097Part07
import Fujii.HardyHigh.Row0097Part08
import Fujii.HardyHigh.Row0097Part09
import Fujii.HardyHigh.Row0097Part10
import Fujii.HardyHigh.Row0097Part11
import Fujii.HardyHigh.Row0097Part12
import Fujii.HardyHigh.Row0097Part13
import Fujii.HardyHigh.Row0097Part14
import Fujii.HardyHigh.Row0097Part15
import Fujii.HardyHigh.Row0097Part16
import Fujii.HardyHigh.Row0097Part17
import Fujii.HardyHigh.Row0097Part18
import Fujii.HardyHigh.Row0097Part19
import Fujii.HardyHigh.Row0097Part20
import Fujii.HardyHigh.Row0097Part21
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
  ⟨highNodesPart00, Row0097Part00.lo⟩,
  ⟨highNodesPart01, Row0097Part01.lo⟩,
  ⟨highNodesPart02, Row0097Part02.lo⟩,
  ⟨highNodesPart03, Row0097Part03.lo⟩,
  ⟨highNodesPart04, Row0097Part04.lo⟩,
  ⟨highNodesPart05, Row0097Part05.lo⟩,
  ⟨highNodesPart06, Row0097Part06.lo⟩,
  ⟨highNodesPart07, Row0097Part07.lo⟩,
  ⟨highNodesPart08, Row0097Part08.lo⟩,
  ⟨highNodesPart09, Row0097Part09.lo⟩,
  ⟨highNodesPart10, Row0097Part10.lo⟩,
  ⟨highNodesPart11, Row0097Part11.lo⟩,
  ⟨highNodesPart12, Row0097Part12.lo⟩,
  ⟨highNodesPart13, Row0097Part13.lo⟩,
  ⟨highNodesPart14, Row0097Part14.lo⟩,
  ⟨highNodesPart15, Row0097Part15.lo⟩,
  ⟨highNodesPart16, Row0097Part16.lo⟩,
  ⟨highNodesPart17, Row0097Part17.lo⟩,
  ⟨highNodesPart18, Row0097Part18.lo⟩,
  ⟨highNodesPart19, Row0097Part19.lo⟩,
  ⟨highNodesPart20, Row0097Part20.lo⟩,
  ⟨highNodesPart21, Row0097Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa566c36a10c413764ae641acd3a9bcf99397142b1cc6e20466b0b67087f47bee62d0b468a6bab5828eaa4e66d1f41062ed205fbf78e5ed62871407c3f6dee2f7c41126984ff9d1f55b7f3aafaa81fe0327a319e8d1ff89e4186bd11d2985edadc8cea889b79c091f240bef6ec9f3ab214471239d8432d99a4183adae120a56019667b302ac25e3e5ea456af1e3676800f4157d4c302f1b5e9f55731f97d6a6f686ae357fc7b17dc6f8c56b2fd97f05a0e5834d5274988440e81996bb8383044f3717ac9ce0906920a03c9196c62e2edec75457d6d9b9d5f659b451946e6cd987fa355a4f402f843ddad3bb8c5e0a383494d456c0c5e0a7e11fdf316f1e581b0fcf4501f2acf60883e47552fbb5c64c4e9240193216b2534d52a9aaa705fd412c3bb9889d939f3d62d2044f62f09167b88dae02bc7dce1b9a915a08f4a6167065dd6e9f59e55f7123b203e24e3dcbdbfe5fb02764373ba0053e2d427bd41fc417dd7d77732442613812aab13c9610e60bd77ae668f7a4fd6262f699395c0f50fdf46fb99875726ac01a21c1c48f82cb08b4f082b1662c6858337b1377c89d2150d6b97da5e476b2ae829a242ed70236edc9 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0097Part00.lo_sum,
    Row0097Part01.lo_sum,
    Row0097Part02.lo_sum,
    Row0097Part03.lo_sum,
    Row0097Part04.lo_sum,
    Row0097Part05.lo_sum,
    Row0097Part06.lo_sum,
    Row0097Part07.lo_sum,
    Row0097Part08.lo_sum,
    Row0097Part09.lo_sum,
    Row0097Part10.lo_sum,
    Row0097Part11.lo_sum,
    Row0097Part12.lo_sum,
    Row0097Part13.lo_sum,
    Row0097Part14.lo_sum,
    Row0097Part15.lo_sum,
    Row0097Part16.lo_sum,
    Row0097Part17.lo_sum,
    Row0097Part18.lo_sum,
    Row0097Part19.lo_sum,
    Row0097Part20.lo_sum,
    Row0097Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0097Part00.hi⟩,
  ⟨highNodesPart01, Row0097Part01.hi⟩,
  ⟨highNodesPart02, Row0097Part02.hi⟩,
  ⟨highNodesPart03, Row0097Part03.hi⟩,
  ⟨highNodesPart04, Row0097Part04.hi⟩,
  ⟨highNodesPart05, Row0097Part05.hi⟩,
  ⟨highNodesPart06, Row0097Part06.hi⟩,
  ⟨highNodesPart07, Row0097Part07.hi⟩,
  ⟨highNodesPart08, Row0097Part08.hi⟩,
  ⟨highNodesPart09, Row0097Part09.hi⟩,
  ⟨highNodesPart10, Row0097Part10.hi⟩,
  ⟨highNodesPart11, Row0097Part11.hi⟩,
  ⟨highNodesPart12, Row0097Part12.hi⟩,
  ⟨highNodesPart13, Row0097Part13.hi⟩,
  ⟨highNodesPart14, Row0097Part14.hi⟩,
  ⟨highNodesPart15, Row0097Part15.hi⟩,
  ⟨highNodesPart16, Row0097Part16.hi⟩,
  ⟨highNodesPart17, Row0097Part17.hi⟩,
  ⟨highNodesPart18, Row0097Part18.hi⟩,
  ⟨highNodesPart19, Row0097Part19.hi⟩,
  ⟨highNodesPart20, Row0097Part20.hi⟩,
  ⟨highNodesPart21, Row0097Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa566c36a10c413764ae641acd3a9bcf99397142b1cc6e20466b0b67087f47bee62d0b468a6bab5828eaa4e66d1f41062ed205fbf78e5ed62871407c3f6dee2f7c41126984ff9d1f55b7f3aafaa81fe0327a319e8d1ff89e4186bd11d2985edadc8cea889b79c091f240bef6ec9f3ab214471239d8432d99a4183adae120a56019667b302ac25e3e5ea456af1e3676800f4157d4c302f1b5e9f55731f97d6a6f686ae357fc7b17dc6f8c56b2fd97f05a0e5834d5274988440e81996bb8383044f3717ac9ce0906920a03c9196c62e2edec75457d6d9b9d5f659b451946e6cd987fa355a4f402f843ddad3bb8c5e0a383494d456c0c5e0a7e11fdf316f1e581b0fcf4501f2acf60883e47552fbb5c64c4e9240193216b2534d52a9aaa705fd412c3bb9889d939f3d62d2044f62f09167b88dae02bc7dce1b9a915a08f4a6167065dd6e9f59e55f7123b203e24e3dcbdbfe5fb02764373ba0053e2d427bd41fc417dd7d77732442613812aab13c9610e60bd77ae668f7a4fd6262f699395c0f50fdf46fb99875726ac01a21c1c48f82cb08b4f082b1662c6858337b1377c89d2150d6b97da5e476b2ae829a242ed70236edce (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0097Part00.hi_sum,
    Row0097Part01.hi_sum,
    Row0097Part02.hi_sum,
    Row0097Part03.hi_sum,
    Row0097Part04.hi_sum,
    Row0097Part05.hi_sum,
    Row0097Part06.hi_sum,
    Row0097Part07.hi_sum,
    Row0097Part08.hi_sum,
    Row0097Part09.hi_sum,
    Row0097Part10.hi_sum,
    Row0097Part11.hi_sum,
    Row0097Part12.hi_sum,
    Row0097Part13.hi_sum,
    Row0097Part14.hi_sum,
    Row0097Part15.hi_sum,
    Row0097Part16.hi_sum,
    Row0097Part17.hi_sum,
    Row0097Part18.hi_sum,
    Row0097Part19.hi_sum,
    Row0097Part20.hi_sum,
    Row0097Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (96 : Fin 1000) = true := by
  have hlo : (rowAt (96 : Fin 1000).val).lo = 0xa566c36a10c413764ae641acd3a9bcf99397142b1cc6e20466b0b67087f47bee62d0b468a6bab5828eaa4e66d1f41062ed205fbf78e5ed62871407c3f6dee2f7c41126984ff9d1f55b7f3aafaa81fe0327a319e8d1ff89e4186bd11d2985edadc8cea889b79c091f240bef6ec9f3ab214471239d8432d99a4183adae120a56019667b302ac25e3e5ea456af1e3676800f4157d4c302f1b5e9f55731f97d6a6f686ae357fc7b17dc6f8c56b2fd97f05a0e5834d5274988440e81996bb8383044f3717ac9ce0906920a03c9196c62e2edec75457d6d9b9d5f659b451946e6cd987fa355a4f402f843ddad3bb8c5e0a383494d456c0c5e0a7e11fdf316f1e581b0fcf4501f2acf60883e47552fbb5c64c4e9240193216b2534d52a9aaa705fd412c3bb9889d939f3d62d2044f62f09167b88dae02bc7dce1b9a915a08f4a6167065dd6e9f59e55f7123b203e24e3dcbdbfe5fb02764373ba0053e2d427bd41fc417dd7d77732442613812aab13c9610e60bd77ae668f7a4fd6262f699395c0f50fdf46fb99875726ac01a21c1c48f82cb08b4f082b1662c6858337b1377c89d2150d6b97da5e476b2ae829a242ed70236edc9 := by decide +kernel
  have hden : bracketDen (focusAt (96 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa566c36a10c413764ae641acd3a9bcf99397142b1cc6e20466b0b67087f47bee62d0b468a6bab5828eaa4e66d1f41062ed205fbf78e5ed62871407c3f6dee2f7c41126984ff9d1f55b7f3aafaa81fe0327a319e8d1ff89e4186bd11d2985edadc8cea889b79c091f240bef6ec9f3ab214471239d8432d99a4183adae120a56019667b302ac25e3e5ea456af1e3676800f4157d4c302f1b5e9f55731f97d6a6f686ae357fc7b17dc6f8c56b2fd97f05a0e5834d5274988440e81996bb8383044f3717ac9ce0906920a03c9196c62e2edec75457d6d9b9d5f659b451946e6cd987fa355a4f402f843ddad3bb8c5e0a383494d456c0c5e0a7e11fdf316f1e581b0fcf4501f2acf60883e47552fbb5c64c4e9240193216b2534d52a9aaa705fd412c3bb9889d939f3d62d2044f62f09167b88dae02bc7dce1b9a915a08f4a6167065dd6e9f59e55f7123b203e24e3dcbdbfe5fb02764373ba0053e2d427bd41fc417dd7d77732442613812aab13c9610e60bd77ae668f7a4fd6262f699395c0f50fdf46fb99875726ac01a21c1c48f82cb08b4f082b1662c6858337b1377c89d2150d6b97da5e476b2ae829a242ed70236edc9 : ℤ) + 5 = 0xa566c36a10c413764ae641acd3a9bcf99397142b1cc6e20466b0b67087f47bee62d0b468a6bab5828eaa4e66d1f41062ed205fbf78e5ed62871407c3f6dee2f7c41126984ff9d1f55b7f3aafaa81fe0327a319e8d1ff89e4186bd11d2985edadc8cea889b79c091f240bef6ec9f3ab214471239d8432d99a4183adae120a56019667b302ac25e3e5ea456af1e3676800f4157d4c302f1b5e9f55731f97d6a6f686ae357fc7b17dc6f8c56b2fd97f05a0e5834d5274988440e81996bb8383044f3717ac9ce0906920a03c9196c62e2edec75457d6d9b9d5f659b451946e6cd987fa355a4f402f843ddad3bb8c5e0a383494d456c0c5e0a7e11fdf316f1e581b0fcf4501f2acf60883e47552fbb5c64c4e9240193216b2534d52a9aaa705fd412c3bb9889d939f3d62d2044f62f09167b88dae02bc7dce1b9a915a08f4a6167065dd6e9f59e55f7123b203e24e3dcbdbfe5fb02764373ba0053e2d427bd41fc417dd7d77732442613812aab13c9610e60bd77ae668f7a4fd6262f699395c0f50fdf46fb99875726ac01a21c1c48f82cb08b4f082b1662c6858337b1377c89d2150d6b97da5e476b2ae829a242ed70236edce by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0097 :
    betaHardy (catalogLo (96 : Fin 1000)) * betaHardy (catalogHi (96 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
