import Fujii.HardyHigh.Row0099Part00
import Fujii.HardyHigh.Row0099Part01
import Fujii.HardyHigh.Row0099Part02
import Fujii.HardyHigh.Row0099Part03
import Fujii.HardyHigh.Row0099Part04
import Fujii.HardyHigh.Row0099Part05
import Fujii.HardyHigh.Row0099Part06
import Fujii.HardyHigh.Row0099Part07
import Fujii.HardyHigh.Row0099Part08
import Fujii.HardyHigh.Row0099Part09
import Fujii.HardyHigh.Row0099Part10
import Fujii.HardyHigh.Row0099Part11
import Fujii.HardyHigh.Row0099Part12
import Fujii.HardyHigh.Row0099Part13
import Fujii.HardyHigh.Row0099Part14
import Fujii.HardyHigh.Row0099Part15
import Fujii.HardyHigh.Row0099Part16
import Fujii.HardyHigh.Row0099Part17
import Fujii.HardyHigh.Row0099Part18
import Fujii.HardyHigh.Row0099Part19
import Fujii.HardyHigh.Row0099Part20
import Fujii.HardyHigh.Row0099Part21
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
  ⟨highNodesPart00, Row0099Part00.lo⟩,
  ⟨highNodesPart01, Row0099Part01.lo⟩,
  ⟨highNodesPart02, Row0099Part02.lo⟩,
  ⟨highNodesPart03, Row0099Part03.lo⟩,
  ⟨highNodesPart04, Row0099Part04.lo⟩,
  ⟨highNodesPart05, Row0099Part05.lo⟩,
  ⟨highNodesPart06, Row0099Part06.lo⟩,
  ⟨highNodesPart07, Row0099Part07.lo⟩,
  ⟨highNodesPart08, Row0099Part08.lo⟩,
  ⟨highNodesPart09, Row0099Part09.lo⟩,
  ⟨highNodesPart10, Row0099Part10.lo⟩,
  ⟨highNodesPart11, Row0099Part11.lo⟩,
  ⟨highNodesPart12, Row0099Part12.lo⟩,
  ⟨highNodesPart13, Row0099Part13.lo⟩,
  ⟨highNodesPart14, Row0099Part14.lo⟩,
  ⟨highNodesPart15, Row0099Part15.lo⟩,
  ⟨highNodesPart16, Row0099Part16.lo⟩,
  ⟨highNodesPart17, Row0099Part17.lo⟩,
  ⟨highNodesPart18, Row0099Part18.lo⟩,
  ⟨highNodesPart19, Row0099Part19.lo⟩,
  ⟨highNodesPart20, Row0099Part20.lo⟩,
  ⟨highNodesPart21, Row0099Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa80b5f290cb4c3804a7a54e70deb02b1a7eec5fba6dbe18da21379c902cfed4bd6a9c5a75f5884eaae984898fae1265a3ca543c8cbad2334af7ef64a32bfa5a1afb7ca2c6b9750b68ac7fb5a66f4febbf95726fdb2823b24722bc22491d836e036733436ef888569214ff70ee78d122c3011f022d8cb3987c876bbb60fd2831de1ba39184cad4a9e89d6248b5cbf4408f855c5a176ada834115f2ff32e5c2348c87885fd8aac2a1caf1aa5f8a4873052f908a729e7fecee74c424be429e2e5461ba0fc4fcfc0b663dd7f42fece7dd42fb668633192229d117bd37a4835e761a83e04da758e96b1d9373084c2771c52d06e8ce8bfcc195838ccd9f87120035efa3320907276518ec018f0275f9230b4d85fd8e4f83d6462ac84db99cce0750e2fc7125d6716bce5200f142eeb2163d9b9e17d7566044d0108895ff60fe18610d83a457c7c13daa8479f39d70dce3ba5fb21ec63bf0b64b5813a539eb3b0089a013170e7db44d5b8f927b26852a142d3f9ec9787c7eb1c8b33235b1a8bf4e315cafa9225db26720fa478aeef1376f9f98705f645723bb3d17b69907f06e9d47828f564c33bf568432e9df3988ffc7fbc033b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0099Part00.lo_sum,
    Row0099Part01.lo_sum,
    Row0099Part02.lo_sum,
    Row0099Part03.lo_sum,
    Row0099Part04.lo_sum,
    Row0099Part05.lo_sum,
    Row0099Part06.lo_sum,
    Row0099Part07.lo_sum,
    Row0099Part08.lo_sum,
    Row0099Part09.lo_sum,
    Row0099Part10.lo_sum,
    Row0099Part11.lo_sum,
    Row0099Part12.lo_sum,
    Row0099Part13.lo_sum,
    Row0099Part14.lo_sum,
    Row0099Part15.lo_sum,
    Row0099Part16.lo_sum,
    Row0099Part17.lo_sum,
    Row0099Part18.lo_sum,
    Row0099Part19.lo_sum,
    Row0099Part20.lo_sum,
    Row0099Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0099Part00.hi⟩,
  ⟨highNodesPart01, Row0099Part01.hi⟩,
  ⟨highNodesPart02, Row0099Part02.hi⟩,
  ⟨highNodesPart03, Row0099Part03.hi⟩,
  ⟨highNodesPart04, Row0099Part04.hi⟩,
  ⟨highNodesPart05, Row0099Part05.hi⟩,
  ⟨highNodesPart06, Row0099Part06.hi⟩,
  ⟨highNodesPart07, Row0099Part07.hi⟩,
  ⟨highNodesPart08, Row0099Part08.hi⟩,
  ⟨highNodesPart09, Row0099Part09.hi⟩,
  ⟨highNodesPart10, Row0099Part10.hi⟩,
  ⟨highNodesPart11, Row0099Part11.hi⟩,
  ⟨highNodesPart12, Row0099Part12.hi⟩,
  ⟨highNodesPart13, Row0099Part13.hi⟩,
  ⟨highNodesPart14, Row0099Part14.hi⟩,
  ⟨highNodesPart15, Row0099Part15.hi⟩,
  ⟨highNodesPart16, Row0099Part16.hi⟩,
  ⟨highNodesPart17, Row0099Part17.hi⟩,
  ⟨highNodesPart18, Row0099Part18.hi⟩,
  ⟨highNodesPart19, Row0099Part19.hi⟩,
  ⟨highNodesPart20, Row0099Part20.hi⟩,
  ⟨highNodesPart21, Row0099Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa80b5f290cb4c3804a7a54e70deb02b1a7eec5fba6dbe18da21379c902cfed4bd6a9c5a75f5884eaae984898fae1265a3ca543c8cbad2334af7ef64a32bfa5a1afb7ca2c6b9750b68ac7fb5a66f4febbf95726fdb2823b24722bc22491d836e036733436ef888569214ff70ee78d122c3011f022d8cb3987c876bbb60fd2831de1ba39184cad4a9e89d6248b5cbf4408f855c5a176ada834115f2ff32e5c2348c87885fd8aac2a1caf1aa5f8a4873052f908a729e7fecee74c424be429e2e5461ba0fc4fcfc0b663dd7f42fece7dd42fb668633192229d117bd37a4835e761a83e04da758e96b1d9373084c2771c52d06e8ce8bfcc195838ccd9f87120035efa3320907276518ec018f0275f9230b4d85fd8e4f83d6462ac84db99cce0750e2fc7125d6716bce5200f142eeb2163d9b9e17d7566044d0108895ff60fe18610d83a457c7c13daa8479f39d70dce3ba5fb21ec63bf0b64b5813a539eb3b0089a013170e7db44d5b8f927b26852a142d3f9ec9787c7eb1c8b33235b1a8bf4e315cafa9225db26720fa478aeef1376f9f98705f645723bb3d17b69907f06e9d47828f564c33bf568432e9df3988ffc7fbc0340 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0099Part00.hi_sum,
    Row0099Part01.hi_sum,
    Row0099Part02.hi_sum,
    Row0099Part03.hi_sum,
    Row0099Part04.hi_sum,
    Row0099Part05.hi_sum,
    Row0099Part06.hi_sum,
    Row0099Part07.hi_sum,
    Row0099Part08.hi_sum,
    Row0099Part09.hi_sum,
    Row0099Part10.hi_sum,
    Row0099Part11.hi_sum,
    Row0099Part12.hi_sum,
    Row0099Part13.hi_sum,
    Row0099Part14.hi_sum,
    Row0099Part15.hi_sum,
    Row0099Part16.hi_sum,
    Row0099Part17.hi_sum,
    Row0099Part18.hi_sum,
    Row0099Part19.hi_sum,
    Row0099Part20.hi_sum,
    Row0099Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (98 : Fin 1000) = true := by
  have hlo : (rowAt (98 : Fin 1000).val).lo = 0xa80b5f290cb4c3804a7a54e70deb02b1a7eec5fba6dbe18da21379c902cfed4bd6a9c5a75f5884eaae984898fae1265a3ca543c8cbad2334af7ef64a32bfa5a1afb7ca2c6b9750b68ac7fb5a66f4febbf95726fdb2823b24722bc22491d836e036733436ef888569214ff70ee78d122c3011f022d8cb3987c876bbb60fd2831de1ba39184cad4a9e89d6248b5cbf4408f855c5a176ada834115f2ff32e5c2348c87885fd8aac2a1caf1aa5f8a4873052f908a729e7fecee74c424be429e2e5461ba0fc4fcfc0b663dd7f42fece7dd42fb668633192229d117bd37a4835e761a83e04da758e96b1d9373084c2771c52d06e8ce8bfcc195838ccd9f87120035efa3320907276518ec018f0275f9230b4d85fd8e4f83d6462ac84db99cce0750e2fc7125d6716bce5200f142eeb2163d9b9e17d7566044d0108895ff60fe18610d83a457c7c13daa8479f39d70dce3ba5fb21ec63bf0b64b5813a539eb3b0089a013170e7db44d5b8f927b26852a142d3f9ec9787c7eb1c8b33235b1a8bf4e315cafa9225db26720fa478aeef1376f9f98705f645723bb3d17b69907f06e9d47828f564c33bf568432e9df3988ffc7fbc033b := by decide +kernel
  have hden : bracketDen (focusAt (98 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa80b5f290cb4c3804a7a54e70deb02b1a7eec5fba6dbe18da21379c902cfed4bd6a9c5a75f5884eaae984898fae1265a3ca543c8cbad2334af7ef64a32bfa5a1afb7ca2c6b9750b68ac7fb5a66f4febbf95726fdb2823b24722bc22491d836e036733436ef888569214ff70ee78d122c3011f022d8cb3987c876bbb60fd2831de1ba39184cad4a9e89d6248b5cbf4408f855c5a176ada834115f2ff32e5c2348c87885fd8aac2a1caf1aa5f8a4873052f908a729e7fecee74c424be429e2e5461ba0fc4fcfc0b663dd7f42fece7dd42fb668633192229d117bd37a4835e761a83e04da758e96b1d9373084c2771c52d06e8ce8bfcc195838ccd9f87120035efa3320907276518ec018f0275f9230b4d85fd8e4f83d6462ac84db99cce0750e2fc7125d6716bce5200f142eeb2163d9b9e17d7566044d0108895ff60fe18610d83a457c7c13daa8479f39d70dce3ba5fb21ec63bf0b64b5813a539eb3b0089a013170e7db44d5b8f927b26852a142d3f9ec9787c7eb1c8b33235b1a8bf4e315cafa9225db26720fa478aeef1376f9f98705f645723bb3d17b69907f06e9d47828f564c33bf568432e9df3988ffc7fbc033b : ℤ) + 5 = 0xa80b5f290cb4c3804a7a54e70deb02b1a7eec5fba6dbe18da21379c902cfed4bd6a9c5a75f5884eaae984898fae1265a3ca543c8cbad2334af7ef64a32bfa5a1afb7ca2c6b9750b68ac7fb5a66f4febbf95726fdb2823b24722bc22491d836e036733436ef888569214ff70ee78d122c3011f022d8cb3987c876bbb60fd2831de1ba39184cad4a9e89d6248b5cbf4408f855c5a176ada834115f2ff32e5c2348c87885fd8aac2a1caf1aa5f8a4873052f908a729e7fecee74c424be429e2e5461ba0fc4fcfc0b663dd7f42fece7dd42fb668633192229d117bd37a4835e761a83e04da758e96b1d9373084c2771c52d06e8ce8bfcc195838ccd9f87120035efa3320907276518ec018f0275f9230b4d85fd8e4f83d6462ac84db99cce0750e2fc7125d6716bce5200f142eeb2163d9b9e17d7566044d0108895ff60fe18610d83a457c7c13daa8479f39d70dce3ba5fb21ec63bf0b64b5813a539eb3b0089a013170e7db44d5b8f927b26852a142d3f9ec9787c7eb1c8b33235b1a8bf4e315cafa9225db26720fa478aeef1376f9f98705f645723bb3d17b69907f06e9d47828f564c33bf568432e9df3988ffc7fbc0340 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0099 :
    betaHardy (catalogLo (98 : Fin 1000)) * betaHardy (catalogHi (98 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
