import Fujii.HardyHigh.Row0148Part00
import Fujii.HardyHigh.Row0148Part01
import Fujii.HardyHigh.Row0148Part02
import Fujii.HardyHigh.Row0148Part03
import Fujii.HardyHigh.Row0148Part04
import Fujii.HardyHigh.Row0148Part05
import Fujii.HardyHigh.Row0148Part06
import Fujii.HardyHigh.Row0148Part07
import Fujii.HardyHigh.Row0148Part08
import Fujii.HardyHigh.Row0148Part09
import Fujii.HardyHigh.Row0148Part10
import Fujii.HardyHigh.Row0148Part11
import Fujii.HardyHigh.Row0148Part12
import Fujii.HardyHigh.Row0148Part13
import Fujii.HardyHigh.Row0148Part14
import Fujii.HardyHigh.Row0148Part15
import Fujii.HardyHigh.Row0148Part16
import Fujii.HardyHigh.Row0148Part17
import Fujii.HardyHigh.Row0148Part18
import Fujii.HardyHigh.Row0148Part19
import Fujii.HardyHigh.Row0148Part20
import Fujii.HardyHigh.Row0148Part21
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
  ⟨highNodesPart00, Row0148Part00.lo⟩,
  ⟨highNodesPart01, Row0148Part01.lo⟩,
  ⟨highNodesPart02, Row0148Part02.lo⟩,
  ⟨highNodesPart03, Row0148Part03.lo⟩,
  ⟨highNodesPart04, Row0148Part04.lo⟩,
  ⟨highNodesPart05, Row0148Part05.lo⟩,
  ⟨highNodesPart06, Row0148Part06.lo⟩,
  ⟨highNodesPart07, Row0148Part07.lo⟩,
  ⟨highNodesPart08, Row0148Part08.lo⟩,
  ⟨highNodesPart09, Row0148Part09.lo⟩,
  ⟨highNodesPart10, Row0148Part10.lo⟩,
  ⟨highNodesPart11, Row0148Part11.lo⟩,
  ⟨highNodesPart12, Row0148Part12.lo⟩,
  ⟨highNodesPart13, Row0148Part13.lo⟩,
  ⟨highNodesPart14, Row0148Part14.lo⟩,
  ⟨highNodesPart15, Row0148Part15.lo⟩,
  ⟨highNodesPart16, Row0148Part16.lo⟩,
  ⟨highNodesPart17, Row0148Part17.lo⟩,
  ⟨highNodesPart18, Row0148Part18.lo⟩,
  ⟨highNodesPart19, Row0148Part19.lo⟩,
  ⟨highNodesPart20, Row0148Part20.lo⟩,
  ⟨highNodesPart21, Row0148Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe819b92bf981a02a7e36808cfa4202f98f1752fa5a094b12b235461c37e30f6fccd3640528b9b5bc75e7c3eebf86b124e7faa8d154563a4f0ef83194ae0974ab6551315445c3e9ffbae376b5ceb510491d63c375739d912f0b085fcc147ecd8d02fc2221e011eec4d48adb6ce9a05ee7f7b0dc0fb1746b9bd4b92370c2d0bee6314a2d3f66a6b5f9d417984c517db6f82e5c1f4b9e24759f7afe6a5c1880cd7b678f90e5c76085ea262ba76be230ccccefb37661d611a1aab0f22282b8c32a21abf4068f8ba20d85bf4904473574266cb66ae7b9588865d515b8860502f5e6c26e955ca35c429157ab0b33039818d9a1e43e619996caa0df2cd975f10385a3890aa79fe298d7020357edc710643704e544c295e32ae6e05ef691fcce2ff00549602da455d8544f1fd715bbd4259a4286ce709142f3df137f7ad4de62111d92a71b8bfcf86dbd87fde5be9f9882d622a2aa6f851dd5218c1716094576cbcaaa484c28e53cecfb18e13c458b5d75b483d25dfbd020e4ae15909b8fc48d16d1f664a7da382f5e440342a3d88eba44a2e669173216fc25036bd93e56f7ef3a6420f525dff2e814c26c4406a248653a03694231 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0148Part00.lo_sum,
    Row0148Part01.lo_sum,
    Row0148Part02.lo_sum,
    Row0148Part03.lo_sum,
    Row0148Part04.lo_sum,
    Row0148Part05.lo_sum,
    Row0148Part06.lo_sum,
    Row0148Part07.lo_sum,
    Row0148Part08.lo_sum,
    Row0148Part09.lo_sum,
    Row0148Part10.lo_sum,
    Row0148Part11.lo_sum,
    Row0148Part12.lo_sum,
    Row0148Part13.lo_sum,
    Row0148Part14.lo_sum,
    Row0148Part15.lo_sum,
    Row0148Part16.lo_sum,
    Row0148Part17.lo_sum,
    Row0148Part18.lo_sum,
    Row0148Part19.lo_sum,
    Row0148Part20.lo_sum,
    Row0148Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0148Part00.hi⟩,
  ⟨highNodesPart01, Row0148Part01.hi⟩,
  ⟨highNodesPart02, Row0148Part02.hi⟩,
  ⟨highNodesPart03, Row0148Part03.hi⟩,
  ⟨highNodesPart04, Row0148Part04.hi⟩,
  ⟨highNodesPart05, Row0148Part05.hi⟩,
  ⟨highNodesPart06, Row0148Part06.hi⟩,
  ⟨highNodesPart07, Row0148Part07.hi⟩,
  ⟨highNodesPart08, Row0148Part08.hi⟩,
  ⟨highNodesPart09, Row0148Part09.hi⟩,
  ⟨highNodesPart10, Row0148Part10.hi⟩,
  ⟨highNodesPart11, Row0148Part11.hi⟩,
  ⟨highNodesPart12, Row0148Part12.hi⟩,
  ⟨highNodesPart13, Row0148Part13.hi⟩,
  ⟨highNodesPart14, Row0148Part14.hi⟩,
  ⟨highNodesPart15, Row0148Part15.hi⟩,
  ⟨highNodesPart16, Row0148Part16.hi⟩,
  ⟨highNodesPart17, Row0148Part17.hi⟩,
  ⟨highNodesPart18, Row0148Part18.hi⟩,
  ⟨highNodesPart19, Row0148Part19.hi⟩,
  ⟨highNodesPart20, Row0148Part20.hi⟩,
  ⟨highNodesPart21, Row0148Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe819b92bf981a02a7e36808cfa4202f98f1752fa5a094b12b235461c37e30f6fccd3640528b9b5bc75e7c3eebf86b124e7faa8d154563a4f0ef83194ae0974ab6551315445c3e9ffbae376b5ceb510491d63c375739d912f0b085fcc147ecd8d02fc2221e011eec4d48adb6ce9a05ee7f7b0dc0fb1746b9bd4b92370c2d0bee6314a2d3f66a6b5f9d417984c517db6f82e5c1f4b9e24759f7afe6a5c1880cd7b678f90e5c76085ea262ba76be230ccccefb37661d611a1aab0f22282b8c32a21abf4068f8ba20d85bf4904473574266cb66ae7b9588865d515b8860502f5e6c26e955ca35c429157ab0b33039818d9a1e43e619996caa0df2cd975f10385a3890aa79fe298d7020357edc710643704e544c295e32ae6e05ef691fcce2ff00549602da455d8544f1fd715bbd4259a4286ce709142f3df137f7ad4de62111d92a71b8bfcf86dbd87fde5be9f9882d622a2aa6f851dd5218c1716094576cbcaaa484c28e53cecfb18e13c458b5d75b483d25dfbd020e4ae15909b8fc48d16d1f664a7da382f5e440342a3d88eba44a2e669173216fc25036bd93e56f7ef3a6420f525dff2e814c26c4406a248653a03694236 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0148Part00.hi_sum,
    Row0148Part01.hi_sum,
    Row0148Part02.hi_sum,
    Row0148Part03.hi_sum,
    Row0148Part04.hi_sum,
    Row0148Part05.hi_sum,
    Row0148Part06.hi_sum,
    Row0148Part07.hi_sum,
    Row0148Part08.hi_sum,
    Row0148Part09.hi_sum,
    Row0148Part10.hi_sum,
    Row0148Part11.hi_sum,
    Row0148Part12.hi_sum,
    Row0148Part13.hi_sum,
    Row0148Part14.hi_sum,
    Row0148Part15.hi_sum,
    Row0148Part16.hi_sum,
    Row0148Part17.hi_sum,
    Row0148Part18.hi_sum,
    Row0148Part19.hi_sum,
    Row0148Part20.hi_sum,
    Row0148Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (147 : Fin 1000) = true := by
  have hlo : (rowAt (147 : Fin 1000).val).lo = 0xe819b92bf981a02a7e36808cfa4202f98f1752fa5a094b12b235461c37e30f6fccd3640528b9b5bc75e7c3eebf86b124e7faa8d154563a4f0ef83194ae0974ab6551315445c3e9ffbae376b5ceb510491d63c375739d912f0b085fcc147ecd8d02fc2221e011eec4d48adb6ce9a05ee7f7b0dc0fb1746b9bd4b92370c2d0bee6314a2d3f66a6b5f9d417984c517db6f82e5c1f4b9e24759f7afe6a5c1880cd7b678f90e5c76085ea262ba76be230ccccefb37661d611a1aab0f22282b8c32a21abf4068f8ba20d85bf4904473574266cb66ae7b9588865d515b8860502f5e6c26e955ca35c429157ab0b33039818d9a1e43e619996caa0df2cd975f10385a3890aa79fe298d7020357edc710643704e544c295e32ae6e05ef691fcce2ff00549602da455d8544f1fd715bbd4259a4286ce709142f3df137f7ad4de62111d92a71b8bfcf86dbd87fde5be9f9882d622a2aa6f851dd5218c1716094576cbcaaa484c28e53cecfb18e13c458b5d75b483d25dfbd020e4ae15909b8fc48d16d1f664a7da382f5e440342a3d88eba44a2e669173216fc25036bd93e56f7ef3a6420f525dff2e814c26c4406a248653a03694231 := by decide +kernel
  have hden : bracketDen (focusAt (147 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe819b92bf981a02a7e36808cfa4202f98f1752fa5a094b12b235461c37e30f6fccd3640528b9b5bc75e7c3eebf86b124e7faa8d154563a4f0ef83194ae0974ab6551315445c3e9ffbae376b5ceb510491d63c375739d912f0b085fcc147ecd8d02fc2221e011eec4d48adb6ce9a05ee7f7b0dc0fb1746b9bd4b92370c2d0bee6314a2d3f66a6b5f9d417984c517db6f82e5c1f4b9e24759f7afe6a5c1880cd7b678f90e5c76085ea262ba76be230ccccefb37661d611a1aab0f22282b8c32a21abf4068f8ba20d85bf4904473574266cb66ae7b9588865d515b8860502f5e6c26e955ca35c429157ab0b33039818d9a1e43e619996caa0df2cd975f10385a3890aa79fe298d7020357edc710643704e544c295e32ae6e05ef691fcce2ff00549602da455d8544f1fd715bbd4259a4286ce709142f3df137f7ad4de62111d92a71b8bfcf86dbd87fde5be9f9882d622a2aa6f851dd5218c1716094576cbcaaa484c28e53cecfb18e13c458b5d75b483d25dfbd020e4ae15909b8fc48d16d1f664a7da382f5e440342a3d88eba44a2e669173216fc25036bd93e56f7ef3a6420f525dff2e814c26c4406a248653a03694231 : ℤ) + 5 = 0xe819b92bf981a02a7e36808cfa4202f98f1752fa5a094b12b235461c37e30f6fccd3640528b9b5bc75e7c3eebf86b124e7faa8d154563a4f0ef83194ae0974ab6551315445c3e9ffbae376b5ceb510491d63c375739d912f0b085fcc147ecd8d02fc2221e011eec4d48adb6ce9a05ee7f7b0dc0fb1746b9bd4b92370c2d0bee6314a2d3f66a6b5f9d417984c517db6f82e5c1f4b9e24759f7afe6a5c1880cd7b678f90e5c76085ea262ba76be230ccccefb37661d611a1aab0f22282b8c32a21abf4068f8ba20d85bf4904473574266cb66ae7b9588865d515b8860502f5e6c26e955ca35c429157ab0b33039818d9a1e43e619996caa0df2cd975f10385a3890aa79fe298d7020357edc710643704e544c295e32ae6e05ef691fcce2ff00549602da455d8544f1fd715bbd4259a4286ce709142f3df137f7ad4de62111d92a71b8bfcf86dbd87fde5be9f9882d622a2aa6f851dd5218c1716094576cbcaaa484c28e53cecfb18e13c458b5d75b483d25dfbd020e4ae15909b8fc48d16d1f664a7da382f5e440342a3d88eba44a2e669173216fc25036bd93e56f7ef3a6420f525dff2e814c26c4406a248653a03694236 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0148 :
    betaHardy (catalogLo (147 : Fin 1000)) * betaHardy (catalogHi (147 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
