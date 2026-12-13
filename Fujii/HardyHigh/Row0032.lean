import Fujii.HardyHigh.Row0032Part00
import Fujii.HardyHigh.Row0032Part01
import Fujii.HardyHigh.Row0032Part02
import Fujii.HardyHigh.Row0032Part03
import Fujii.HardyHigh.Row0032Part04
import Fujii.HardyHigh.Row0032Part05
import Fujii.HardyHigh.Row0032Part06
import Fujii.HardyHigh.Row0032Part07
import Fujii.HardyHigh.Row0032Part08
import Fujii.HardyHigh.Row0032Part09
import Fujii.HardyHigh.Row0032Part10
import Fujii.HardyHigh.Row0032Part11
import Fujii.HardyHigh.Row0032Part12
import Fujii.HardyHigh.Row0032Part13
import Fujii.HardyHigh.Row0032Part14
import Fujii.HardyHigh.Row0032Part15
import Fujii.HardyHigh.Row0032Part16
import Fujii.HardyHigh.Row0032Part17
import Fujii.HardyHigh.Row0032Part18
import Fujii.HardyHigh.Row0032Part19
import Fujii.HardyHigh.Row0032Part20
import Fujii.HardyHigh.Row0032Part21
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
  ⟨highNodesPart00, Row0032Part00.lo⟩,
  ⟨highNodesPart01, Row0032Part01.lo⟩,
  ⟨highNodesPart02, Row0032Part02.lo⟩,
  ⟨highNodesPart03, Row0032Part03.lo⟩,
  ⟨highNodesPart04, Row0032Part04.lo⟩,
  ⟨highNodesPart05, Row0032Part05.lo⟩,
  ⟨highNodesPart06, Row0032Part06.lo⟩,
  ⟨highNodesPart07, Row0032Part07.lo⟩,
  ⟨highNodesPart08, Row0032Part08.lo⟩,
  ⟨highNodesPart09, Row0032Part09.lo⟩,
  ⟨highNodesPart10, Row0032Part10.lo⟩,
  ⟨highNodesPart11, Row0032Part11.lo⟩,
  ⟨highNodesPart12, Row0032Part12.lo⟩,
  ⟨highNodesPart13, Row0032Part13.lo⟩,
  ⟨highNodesPart14, Row0032Part14.lo⟩,
  ⟨highNodesPart15, Row0032Part15.lo⟩,
  ⟨highNodesPart16, Row0032Part16.lo⟩,
  ⟨highNodesPart17, Row0032Part17.lo⟩,
  ⟨highNodesPart18, Row0032Part18.lo⟩,
  ⟨highNodesPart19, Row0032Part19.lo⟩,
  ⟨highNodesPart20, Row0032Part20.lo⟩,
  ⟨highNodesPart21, Row0032Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x462f95d36149dd5a8ba7ace6b97aff55ea46d39d1f8df183a67f59342be0b16cc85a4e93d6e91c67ff137acba2e9186471c17138e30faa30993dfe395c8149c9c3402e3da32ad4e92a946da8fd2f033fe840dd14969cd23280c870b0eca30094346d2c67707b6b9a2e742d088803e39117f26bca363d353bd92cbc2df54e07b28a9ca0c7f04d9677284b2e4f505fc057d36ad0be08cf9a052a6c674f33bcaf8d5508b857f0db1eb5e84c1f4ede438f4539097c13e73764827d00859f7a17a0f36141261d09b91f895138b759f50f1ba1076330105d0dcac86a97b3dfd82a891b0d484d0e7c2d96c9f9de8e12e136fcc84794662a7befadbb62595067939dcad3889e0f55f6228e6fe4314b3f0b76851933c6271ecdef2fd0993f12ced65d7245a33d50423732cda5f8d17377502baafbde5134ce07b8ff8880f2c4fb1203fd46e60450d62ac1194bca5b0e9dd1b548a2384dfbf301fa626c0c62e2a4389f4e35c325d7127923c77b9a37f4c891aac1087ec03f476495d64da2b91df64bf5b5cc05acf52584703b15f116bb137f0c29e90e340eec80ceda60f50528ecf18bfc123125c626ee1e937d91cdcb846b2411682f (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0032Part00.lo_sum,
    Row0032Part01.lo_sum,
    Row0032Part02.lo_sum,
    Row0032Part03.lo_sum,
    Row0032Part04.lo_sum,
    Row0032Part05.lo_sum,
    Row0032Part06.lo_sum,
    Row0032Part07.lo_sum,
    Row0032Part08.lo_sum,
    Row0032Part09.lo_sum,
    Row0032Part10.lo_sum,
    Row0032Part11.lo_sum,
    Row0032Part12.lo_sum,
    Row0032Part13.lo_sum,
    Row0032Part14.lo_sum,
    Row0032Part15.lo_sum,
    Row0032Part16.lo_sum,
    Row0032Part17.lo_sum,
    Row0032Part18.lo_sum,
    Row0032Part19.lo_sum,
    Row0032Part20.lo_sum,
    Row0032Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0032Part00.hi⟩,
  ⟨highNodesPart01, Row0032Part01.hi⟩,
  ⟨highNodesPart02, Row0032Part02.hi⟩,
  ⟨highNodesPart03, Row0032Part03.hi⟩,
  ⟨highNodesPart04, Row0032Part04.hi⟩,
  ⟨highNodesPart05, Row0032Part05.hi⟩,
  ⟨highNodesPart06, Row0032Part06.hi⟩,
  ⟨highNodesPart07, Row0032Part07.hi⟩,
  ⟨highNodesPart08, Row0032Part08.hi⟩,
  ⟨highNodesPart09, Row0032Part09.hi⟩,
  ⟨highNodesPart10, Row0032Part10.hi⟩,
  ⟨highNodesPart11, Row0032Part11.hi⟩,
  ⟨highNodesPart12, Row0032Part12.hi⟩,
  ⟨highNodesPart13, Row0032Part13.hi⟩,
  ⟨highNodesPart14, Row0032Part14.hi⟩,
  ⟨highNodesPart15, Row0032Part15.hi⟩,
  ⟨highNodesPart16, Row0032Part16.hi⟩,
  ⟨highNodesPart17, Row0032Part17.hi⟩,
  ⟨highNodesPart18, Row0032Part18.hi⟩,
  ⟨highNodesPart19, Row0032Part19.hi⟩,
  ⟨highNodesPart20, Row0032Part20.hi⟩,
  ⟨highNodesPart21, Row0032Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x462f95d36149dd5a8ba7ace6b97aff55ea46d39d1f8df183a67f59342be0b16cc85a4e93d6e91c67ff137acba2e9186471c17138e30faa30993dfe395c8149c9c3402e3da32ad4e92a946da8fd2f033fe840dd14969cd23280c870b0eca30094346d2c67707b6b9a2e742d088803e39117f26bca363d353bd92cbc2df54e07b28a9ca0c7f04d9677284b2e4f505fc057d36ad0be08cf9a052a6c674f33bcaf8d5508b857f0db1eb5e84c1f4ede438f4539097c13e73764827d00859f7a17a0f36141261d09b91f895138b759f50f1ba1076330105d0dcac86a97b3dfd82a891b0d484d0e7c2d96c9f9de8e12e136fcc84794662a7befadbb62595067939dcad3889e0f55f6228e6fe4314b3f0b76851933c6271ecdef2fd0993f12ced65d7245a33d50423732cda5f8d17377502baafbde5134ce07b8ff8880f2c4fb1203fd46e60450d62ac1194bca5b0e9dd1b548a2384dfbf301fa626c0c62e2a4389f4e35c325d7127923c77b9a37f4c891aac1087ec03f476495d64da2b91df64bf5b5cc05acf52584703b15f116bb137f0c29e90e340eec80ceda60f50528ecf18bfc123125c626ee1e937d91cdcb846b24116834 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0032Part00.hi_sum,
    Row0032Part01.hi_sum,
    Row0032Part02.hi_sum,
    Row0032Part03.hi_sum,
    Row0032Part04.hi_sum,
    Row0032Part05.hi_sum,
    Row0032Part06.hi_sum,
    Row0032Part07.hi_sum,
    Row0032Part08.hi_sum,
    Row0032Part09.hi_sum,
    Row0032Part10.hi_sum,
    Row0032Part11.hi_sum,
    Row0032Part12.hi_sum,
    Row0032Part13.hi_sum,
    Row0032Part14.hi_sum,
    Row0032Part15.hi_sum,
    Row0032Part16.hi_sum,
    Row0032Part17.hi_sum,
    Row0032Part18.hi_sum,
    Row0032Part19.hi_sum,
    Row0032Part20.hi_sum,
    Row0032Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (31 : Fin 1000) = true := by
  have hlo : (rowAt (31 : Fin 1000).val).lo = 0x462f95d36149dd5a8ba7ace6b97aff55ea46d39d1f8df183a67f59342be0b16cc85a4e93d6e91c67ff137acba2e9186471c17138e30faa30993dfe395c8149c9c3402e3da32ad4e92a946da8fd2f033fe840dd14969cd23280c870b0eca30094346d2c67707b6b9a2e742d088803e39117f26bca363d353bd92cbc2df54e07b28a9ca0c7f04d9677284b2e4f505fc057d36ad0be08cf9a052a6c674f33bcaf8d5508b857f0db1eb5e84c1f4ede438f4539097c13e73764827d00859f7a17a0f36141261d09b91f895138b759f50f1ba1076330105d0dcac86a97b3dfd82a891b0d484d0e7c2d96c9f9de8e12e136fcc84794662a7befadbb62595067939dcad3889e0f55f6228e6fe4314b3f0b76851933c6271ecdef2fd0993f12ced65d7245a33d50423732cda5f8d17377502baafbde5134ce07b8ff8880f2c4fb1203fd46e60450d62ac1194bca5b0e9dd1b548a2384dfbf301fa626c0c62e2a4389f4e35c325d7127923c77b9a37f4c891aac1087ec03f476495d64da2b91df64bf5b5cc05acf52584703b15f116bb137f0c29e90e340eec80ceda60f50528ecf18bfc123125c626ee1e937d91cdcb846b2411682f := by decide +kernel
  have hden : bracketDen (focusAt (31 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x462f95d36149dd5a8ba7ace6b97aff55ea46d39d1f8df183a67f59342be0b16cc85a4e93d6e91c67ff137acba2e9186471c17138e30faa30993dfe395c8149c9c3402e3da32ad4e92a946da8fd2f033fe840dd14969cd23280c870b0eca30094346d2c67707b6b9a2e742d088803e39117f26bca363d353bd92cbc2df54e07b28a9ca0c7f04d9677284b2e4f505fc057d36ad0be08cf9a052a6c674f33bcaf8d5508b857f0db1eb5e84c1f4ede438f4539097c13e73764827d00859f7a17a0f36141261d09b91f895138b759f50f1ba1076330105d0dcac86a97b3dfd82a891b0d484d0e7c2d96c9f9de8e12e136fcc84794662a7befadbb62595067939dcad3889e0f55f6228e6fe4314b3f0b76851933c6271ecdef2fd0993f12ced65d7245a33d50423732cda5f8d17377502baafbde5134ce07b8ff8880f2c4fb1203fd46e60450d62ac1194bca5b0e9dd1b548a2384dfbf301fa626c0c62e2a4389f4e35c325d7127923c77b9a37f4c891aac1087ec03f476495d64da2b91df64bf5b5cc05acf52584703b15f116bb137f0c29e90e340eec80ceda60f50528ecf18bfc123125c626ee1e937d91cdcb846b2411682f : ℤ) + 5 = 0x462f95d36149dd5a8ba7ace6b97aff55ea46d39d1f8df183a67f59342be0b16cc85a4e93d6e91c67ff137acba2e9186471c17138e30faa30993dfe395c8149c9c3402e3da32ad4e92a946da8fd2f033fe840dd14969cd23280c870b0eca30094346d2c67707b6b9a2e742d088803e39117f26bca363d353bd92cbc2df54e07b28a9ca0c7f04d9677284b2e4f505fc057d36ad0be08cf9a052a6c674f33bcaf8d5508b857f0db1eb5e84c1f4ede438f4539097c13e73764827d00859f7a17a0f36141261d09b91f895138b759f50f1ba1076330105d0dcac86a97b3dfd82a891b0d484d0e7c2d96c9f9de8e12e136fcc84794662a7befadbb62595067939dcad3889e0f55f6228e6fe4314b3f0b76851933c6271ecdef2fd0993f12ced65d7245a33d50423732cda5f8d17377502baafbde5134ce07b8ff8880f2c4fb1203fd46e60450d62ac1194bca5b0e9dd1b548a2384dfbf301fa626c0c62e2a4389f4e35c325d7127923c77b9a37f4c891aac1087ec03f476495d64da2b91df64bf5b5cc05acf52584703b15f116bb137f0c29e90e340eec80ceda60f50528ecf18bfc123125c626ee1e937d91cdcb846b24116834 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0032 :
    betaHardy (catalogLo (31 : Fin 1000)) * betaHardy (catalogHi (31 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
