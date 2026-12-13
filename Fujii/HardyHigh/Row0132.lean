import Fujii.HardyHigh.Row0132Part00
import Fujii.HardyHigh.Row0132Part01
import Fujii.HardyHigh.Row0132Part02
import Fujii.HardyHigh.Row0132Part03
import Fujii.HardyHigh.Row0132Part04
import Fujii.HardyHigh.Row0132Part05
import Fujii.HardyHigh.Row0132Part06
import Fujii.HardyHigh.Row0132Part07
import Fujii.HardyHigh.Row0132Part08
import Fujii.HardyHigh.Row0132Part09
import Fujii.HardyHigh.Row0132Part10
import Fujii.HardyHigh.Row0132Part11
import Fujii.HardyHigh.Row0132Part12
import Fujii.HardyHigh.Row0132Part13
import Fujii.HardyHigh.Row0132Part14
import Fujii.HardyHigh.Row0132Part15
import Fujii.HardyHigh.Row0132Part16
import Fujii.HardyHigh.Row0132Part17
import Fujii.HardyHigh.Row0132Part18
import Fujii.HardyHigh.Row0132Part19
import Fujii.HardyHigh.Row0132Part20
import Fujii.HardyHigh.Row0132Part21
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
  ⟨highNodesPart00, Row0132Part00.lo⟩,
  ⟨highNodesPart01, Row0132Part01.lo⟩,
  ⟨highNodesPart02, Row0132Part02.lo⟩,
  ⟨highNodesPart03, Row0132Part03.lo⟩,
  ⟨highNodesPart04, Row0132Part04.lo⟩,
  ⟨highNodesPart05, Row0132Part05.lo⟩,
  ⟨highNodesPart06, Row0132Part06.lo⟩,
  ⟨highNodesPart07, Row0132Part07.lo⟩,
  ⟨highNodesPart08, Row0132Part08.lo⟩,
  ⟨highNodesPart09, Row0132Part09.lo⟩,
  ⟨highNodesPart10, Row0132Part10.lo⟩,
  ⟨highNodesPart11, Row0132Part11.lo⟩,
  ⟨highNodesPart12, Row0132Part12.lo⟩,
  ⟨highNodesPart13, Row0132Part13.lo⟩,
  ⟨highNodesPart14, Row0132Part14.lo⟩,
  ⟨highNodesPart15, Row0132Part15.lo⟩,
  ⟨highNodesPart16, Row0132Part16.lo⟩,
  ⟨highNodesPart17, Row0132Part17.lo⟩,
  ⟨highNodesPart18, Row0132Part18.lo⟩,
  ⟨highNodesPart19, Row0132Part19.lo⟩,
  ⟨highNodesPart20, Row0132Part20.lo⟩,
  ⟨highNodesPart21, Row0132Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd3d55a7a20d20a7211b4391fed39d76367317646f1bf1b09032b86f9e7b262df9fff04d86bcec90a7e47536046671c6b0918bb8c66d6b2e9f7d586fed56655f694923caa44f44796f089f06528a16c45f46788182434546f0c091efa1c9ee6d288fbb9562a4b121cc16b9733bb89ffde05575bdd0437805db3e6ffafa1af6a351d931c9167e79fc51420374475f08519a57f35848796a7e683e1d92cfe48cbbad2fa70064c3327454a2d441847bdffb7c91be7139e19c5bf0566ac20f350faef992aa164f9ecef3e7bff884a9cb5a6d0d1cfe16273e9ea5e26fcc84c5ef7398b7888216f60aee1f0de38617d19effc083c22794fa30c539c4cccce00d3d56a332e88d8991c0feae5c29ee7aaf885dc52bc464b43df4b2d3b57c20ca2584386fb726fe6a48463a6ca831a9590c4fc4d29084383643cf9b1657590bc8ff5ad11052be37ffaf8f404fbda6fe4078470136f578b3a1af33db3a9ece4370a87c9db5f4cf0ba047f72c26543d713f35688be583dd4cd3d90cf48292b9e00e729ecb41d9ef8c25828f2ad0df0c25aaad17a21412cbe22fbc79c004906162ab991df10015aa720b0266313fdf22f505e9a011bdb21 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0132Part00.lo_sum,
    Row0132Part01.lo_sum,
    Row0132Part02.lo_sum,
    Row0132Part03.lo_sum,
    Row0132Part04.lo_sum,
    Row0132Part05.lo_sum,
    Row0132Part06.lo_sum,
    Row0132Part07.lo_sum,
    Row0132Part08.lo_sum,
    Row0132Part09.lo_sum,
    Row0132Part10.lo_sum,
    Row0132Part11.lo_sum,
    Row0132Part12.lo_sum,
    Row0132Part13.lo_sum,
    Row0132Part14.lo_sum,
    Row0132Part15.lo_sum,
    Row0132Part16.lo_sum,
    Row0132Part17.lo_sum,
    Row0132Part18.lo_sum,
    Row0132Part19.lo_sum,
    Row0132Part20.lo_sum,
    Row0132Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0132Part00.hi⟩,
  ⟨highNodesPart01, Row0132Part01.hi⟩,
  ⟨highNodesPart02, Row0132Part02.hi⟩,
  ⟨highNodesPart03, Row0132Part03.hi⟩,
  ⟨highNodesPart04, Row0132Part04.hi⟩,
  ⟨highNodesPart05, Row0132Part05.hi⟩,
  ⟨highNodesPart06, Row0132Part06.hi⟩,
  ⟨highNodesPart07, Row0132Part07.hi⟩,
  ⟨highNodesPart08, Row0132Part08.hi⟩,
  ⟨highNodesPart09, Row0132Part09.hi⟩,
  ⟨highNodesPart10, Row0132Part10.hi⟩,
  ⟨highNodesPart11, Row0132Part11.hi⟩,
  ⟨highNodesPart12, Row0132Part12.hi⟩,
  ⟨highNodesPart13, Row0132Part13.hi⟩,
  ⟨highNodesPart14, Row0132Part14.hi⟩,
  ⟨highNodesPart15, Row0132Part15.hi⟩,
  ⟨highNodesPart16, Row0132Part16.hi⟩,
  ⟨highNodesPart17, Row0132Part17.hi⟩,
  ⟨highNodesPart18, Row0132Part18.hi⟩,
  ⟨highNodesPart19, Row0132Part19.hi⟩,
  ⟨highNodesPart20, Row0132Part20.hi⟩,
  ⟨highNodesPart21, Row0132Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd3d55a7a20d20a7211b4391fed39d76367317646f1bf1b09032b86f9e7b262df9fff04d86bcec90a7e47536046671c6b0918bb8c66d6b2e9f7d586fed56655f694923caa44f44796f089f06528a16c45f46788182434546f0c091efa1c9ee6d288fbb9562a4b121cc16b9733bb89ffde05575bdd0437805db3e6ffafa1af6a351d931c9167e79fc51420374475f08519a57f35848796a7e683e1d92cfe48cbbad2fa70064c3327454a2d441847bdffb7c91be7139e19c5bf0566ac20f350faef992aa164f9ecef3e7bff884a9cb5a6d0d1cfe16273e9ea5e26fcc84c5ef7398b7888216f60aee1f0de38617d19effc083c22794fa30c539c4cccce00d3d56a332e88d8991c0feae5c29ee7aaf885dc52bc464b43df4b2d3b57c20ca2584386fb726fe6a48463a6ca831a9590c4fc4d29084383643cf9b1657590bc8ff5ad11052be37ffaf8f404fbda6fe4078470136f578b3a1af33db3a9ece4370a87c9db5f4cf0ba047f72c26543d713f35688be583dd4cd3d90cf48292b9e00e729ecb41d9ef8c25828f2ad0df0c25aaad17a21412cbe22fbc79c004906162ab991df10015aa720b0266313fdf22f505e9a011bdb26 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0132Part00.hi_sum,
    Row0132Part01.hi_sum,
    Row0132Part02.hi_sum,
    Row0132Part03.hi_sum,
    Row0132Part04.hi_sum,
    Row0132Part05.hi_sum,
    Row0132Part06.hi_sum,
    Row0132Part07.hi_sum,
    Row0132Part08.hi_sum,
    Row0132Part09.hi_sum,
    Row0132Part10.hi_sum,
    Row0132Part11.hi_sum,
    Row0132Part12.hi_sum,
    Row0132Part13.hi_sum,
    Row0132Part14.hi_sum,
    Row0132Part15.hi_sum,
    Row0132Part16.hi_sum,
    Row0132Part17.hi_sum,
    Row0132Part18.hi_sum,
    Row0132Part19.hi_sum,
    Row0132Part20.hi_sum,
    Row0132Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (131 : Fin 1000) = true := by
  have hlo : (rowAt (131 : Fin 1000).val).lo = 0xd3d55a7a20d20a7211b4391fed39d76367317646f1bf1b09032b86f9e7b262df9fff04d86bcec90a7e47536046671c6b0918bb8c66d6b2e9f7d586fed56655f694923caa44f44796f089f06528a16c45f46788182434546f0c091efa1c9ee6d288fbb9562a4b121cc16b9733bb89ffde05575bdd0437805db3e6ffafa1af6a351d931c9167e79fc51420374475f08519a57f35848796a7e683e1d92cfe48cbbad2fa70064c3327454a2d441847bdffb7c91be7139e19c5bf0566ac20f350faef992aa164f9ecef3e7bff884a9cb5a6d0d1cfe16273e9ea5e26fcc84c5ef7398b7888216f60aee1f0de38617d19effc083c22794fa30c539c4cccce00d3d56a332e88d8991c0feae5c29ee7aaf885dc52bc464b43df4b2d3b57c20ca2584386fb726fe6a48463a6ca831a9590c4fc4d29084383643cf9b1657590bc8ff5ad11052be37ffaf8f404fbda6fe4078470136f578b3a1af33db3a9ece4370a87c9db5f4cf0ba047f72c26543d713f35688be583dd4cd3d90cf48292b9e00e729ecb41d9ef8c25828f2ad0df0c25aaad17a21412cbe22fbc79c004906162ab991df10015aa720b0266313fdf22f505e9a011bdb21 := by decide +kernel
  have hden : bracketDen (focusAt (131 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd3d55a7a20d20a7211b4391fed39d76367317646f1bf1b09032b86f9e7b262df9fff04d86bcec90a7e47536046671c6b0918bb8c66d6b2e9f7d586fed56655f694923caa44f44796f089f06528a16c45f46788182434546f0c091efa1c9ee6d288fbb9562a4b121cc16b9733bb89ffde05575bdd0437805db3e6ffafa1af6a351d931c9167e79fc51420374475f08519a57f35848796a7e683e1d92cfe48cbbad2fa70064c3327454a2d441847bdffb7c91be7139e19c5bf0566ac20f350faef992aa164f9ecef3e7bff884a9cb5a6d0d1cfe16273e9ea5e26fcc84c5ef7398b7888216f60aee1f0de38617d19effc083c22794fa30c539c4cccce00d3d56a332e88d8991c0feae5c29ee7aaf885dc52bc464b43df4b2d3b57c20ca2584386fb726fe6a48463a6ca831a9590c4fc4d29084383643cf9b1657590bc8ff5ad11052be37ffaf8f404fbda6fe4078470136f578b3a1af33db3a9ece4370a87c9db5f4cf0ba047f72c26543d713f35688be583dd4cd3d90cf48292b9e00e729ecb41d9ef8c25828f2ad0df0c25aaad17a21412cbe22fbc79c004906162ab991df10015aa720b0266313fdf22f505e9a011bdb21 : ℤ) + 5 = 0xd3d55a7a20d20a7211b4391fed39d76367317646f1bf1b09032b86f9e7b262df9fff04d86bcec90a7e47536046671c6b0918bb8c66d6b2e9f7d586fed56655f694923caa44f44796f089f06528a16c45f46788182434546f0c091efa1c9ee6d288fbb9562a4b121cc16b9733bb89ffde05575bdd0437805db3e6ffafa1af6a351d931c9167e79fc51420374475f08519a57f35848796a7e683e1d92cfe48cbbad2fa70064c3327454a2d441847bdffb7c91be7139e19c5bf0566ac20f350faef992aa164f9ecef3e7bff884a9cb5a6d0d1cfe16273e9ea5e26fcc84c5ef7398b7888216f60aee1f0de38617d19effc083c22794fa30c539c4cccce00d3d56a332e88d8991c0feae5c29ee7aaf885dc52bc464b43df4b2d3b57c20ca2584386fb726fe6a48463a6ca831a9590c4fc4d29084383643cf9b1657590bc8ff5ad11052be37ffaf8f404fbda6fe4078470136f578b3a1af33db3a9ece4370a87c9db5f4cf0ba047f72c26543d713f35688be583dd4cd3d90cf48292b9e00e729ecb41d9ef8c25828f2ad0df0c25aaad17a21412cbe22fbc79c004906162ab991df10015aa720b0266313fdf22f505e9a011bdb26 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0132 :
    betaHardy (catalogLo (131 : Fin 1000)) * betaHardy (catalogHi (131 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
