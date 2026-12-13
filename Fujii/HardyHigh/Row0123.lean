import Fujii.HardyHigh.Row0123Part00
import Fujii.HardyHigh.Row0123Part01
import Fujii.HardyHigh.Row0123Part02
import Fujii.HardyHigh.Row0123Part03
import Fujii.HardyHigh.Row0123Part04
import Fujii.HardyHigh.Row0123Part05
import Fujii.HardyHigh.Row0123Part06
import Fujii.HardyHigh.Row0123Part07
import Fujii.HardyHigh.Row0123Part08
import Fujii.HardyHigh.Row0123Part09
import Fujii.HardyHigh.Row0123Part10
import Fujii.HardyHigh.Row0123Part11
import Fujii.HardyHigh.Row0123Part12
import Fujii.HardyHigh.Row0123Part13
import Fujii.HardyHigh.Row0123Part14
import Fujii.HardyHigh.Row0123Part15
import Fujii.HardyHigh.Row0123Part16
import Fujii.HardyHigh.Row0123Part17
import Fujii.HardyHigh.Row0123Part18
import Fujii.HardyHigh.Row0123Part19
import Fujii.HardyHigh.Row0123Part20
import Fujii.HardyHigh.Row0123Part21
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
  ⟨highNodesPart00, Row0123Part00.lo⟩,
  ⟨highNodesPart01, Row0123Part01.lo⟩,
  ⟨highNodesPart02, Row0123Part02.lo⟩,
  ⟨highNodesPart03, Row0123Part03.lo⟩,
  ⟨highNodesPart04, Row0123Part04.lo⟩,
  ⟨highNodesPart05, Row0123Part05.lo⟩,
  ⟨highNodesPart06, Row0123Part06.lo⟩,
  ⟨highNodesPart07, Row0123Part07.lo⟩,
  ⟨highNodesPart08, Row0123Part08.lo⟩,
  ⟨highNodesPart09, Row0123Part09.lo⟩,
  ⟨highNodesPart10, Row0123Part10.lo⟩,
  ⟨highNodesPart11, Row0123Part11.lo⟩,
  ⟨highNodesPart12, Row0123Part12.lo⟩,
  ⟨highNodesPart13, Row0123Part13.lo⟩,
  ⟨highNodesPart14, Row0123Part14.lo⟩,
  ⟨highNodesPart15, Row0123Part15.lo⟩,
  ⟨highNodesPart16, Row0123Part16.lo⟩,
  ⟨highNodesPart17, Row0123Part17.lo⟩,
  ⟨highNodesPart18, Row0123Part18.lo⟩,
  ⟨highNodesPart19, Row0123Part19.lo⟩,
  ⟨highNodesPart20, Row0123Part20.lo⟩,
  ⟨highNodesPart21, Row0123Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc8297b6a7eec52f0e86a59f127ef918d46c9a1c8a31645aa9e20c27896819a3f78a24775fdd32b39bf3dfbf0029ac03741765c9762304cee4cc78702f52b1269e2f6440f267908da4d9d63daf561e292f0dab80c7366416e4d5001ad5e33791360de36fd8063910fed3f79cbf5803ac53ff353f68e64b665439e96f3bea635be06d30c6e194b2117f98ac5c025a1c1a51e3583ae7e4c2442996af3d3533442cdbc591a12a1311a48a145698bbad3d5678bf730a086b155803ef360a6db9f4ed76a75bc8cab7c5646d645ab7252cf1b4d948e56a09f997dda7bf3c57a83bf6de626ec035d32137a74d12deef03232728ae4b19f395413bb7870103e537c4c20d1fa8226822c38d6235d076042bd502f97369e89daed7fcd39c08692f0012d388c0c5d0c9681113da04462709b1c4424bdbaa95234f6af11eb4172e09de5439ecda378dffaf08033b7e7650077f3d1509c22ce8c876d1aec71accfa4f077641bffb2b5d0ec3ab83bd7fc9edc14aad31bef7b6fcad2169ed0b2b39148846c49248c39a20554d4f7590cdf71d2d5cbf20137d258462bf6a168e67ca7c23be1c06ff1c5ac56abbc49e7cc2383d39c4e3a0bd17b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0123Part00.lo_sum,
    Row0123Part01.lo_sum,
    Row0123Part02.lo_sum,
    Row0123Part03.lo_sum,
    Row0123Part04.lo_sum,
    Row0123Part05.lo_sum,
    Row0123Part06.lo_sum,
    Row0123Part07.lo_sum,
    Row0123Part08.lo_sum,
    Row0123Part09.lo_sum,
    Row0123Part10.lo_sum,
    Row0123Part11.lo_sum,
    Row0123Part12.lo_sum,
    Row0123Part13.lo_sum,
    Row0123Part14.lo_sum,
    Row0123Part15.lo_sum,
    Row0123Part16.lo_sum,
    Row0123Part17.lo_sum,
    Row0123Part18.lo_sum,
    Row0123Part19.lo_sum,
    Row0123Part20.lo_sum,
    Row0123Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0123Part00.hi⟩,
  ⟨highNodesPart01, Row0123Part01.hi⟩,
  ⟨highNodesPart02, Row0123Part02.hi⟩,
  ⟨highNodesPart03, Row0123Part03.hi⟩,
  ⟨highNodesPart04, Row0123Part04.hi⟩,
  ⟨highNodesPart05, Row0123Part05.hi⟩,
  ⟨highNodesPart06, Row0123Part06.hi⟩,
  ⟨highNodesPart07, Row0123Part07.hi⟩,
  ⟨highNodesPart08, Row0123Part08.hi⟩,
  ⟨highNodesPart09, Row0123Part09.hi⟩,
  ⟨highNodesPart10, Row0123Part10.hi⟩,
  ⟨highNodesPart11, Row0123Part11.hi⟩,
  ⟨highNodesPart12, Row0123Part12.hi⟩,
  ⟨highNodesPart13, Row0123Part13.hi⟩,
  ⟨highNodesPart14, Row0123Part14.hi⟩,
  ⟨highNodesPart15, Row0123Part15.hi⟩,
  ⟨highNodesPart16, Row0123Part16.hi⟩,
  ⟨highNodesPart17, Row0123Part17.hi⟩,
  ⟨highNodesPart18, Row0123Part18.hi⟩,
  ⟨highNodesPart19, Row0123Part19.hi⟩,
  ⟨highNodesPart20, Row0123Part20.hi⟩,
  ⟨highNodesPart21, Row0123Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc8297b6a7eec52f0e86a59f127ef918d46c9a1c8a31645aa9e20c27896819a3f78a24775fdd32b39bf3dfbf0029ac03741765c9762304cee4cc78702f52b1269e2f6440f267908da4d9d63daf561e292f0dab80c7366416e4d5001ad5e33791360de36fd8063910fed3f79cbf5803ac53ff353f68e64b665439e96f3bea635be06d30c6e194b2117f98ac5c025a1c1a51e3583ae7e4c2442996af3d3533442cdbc591a12a1311a48a145698bbad3d5678bf730a086b155803ef360a6db9f4ed76a75bc8cab7c5646d645ab7252cf1b4d948e56a09f997dda7bf3c57a83bf6de626ec035d32137a74d12deef03232728ae4b19f395413bb7870103e537c4c20d1fa8226822c38d6235d076042bd502f97369e89daed7fcd39c08692f0012d388c0c5d0c9681113da04462709b1c4424bdbaa95234f6af11eb4172e09de5439ecda378dffaf08033b7e7650077f3d1509c22ce8c876d1aec71accfa4f077641bffb2b5d0ec3ab83bd7fc9edc14aad31bef7b6fcad2169ed0b2b39148846c49248c39a20554d4f7590cdf71d2d5cbf20137d258462bf6a168e67ca7c23be1c06ff1c5ac56abbc49e7cc2383d39c4e3a0bd180 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0123Part00.hi_sum,
    Row0123Part01.hi_sum,
    Row0123Part02.hi_sum,
    Row0123Part03.hi_sum,
    Row0123Part04.hi_sum,
    Row0123Part05.hi_sum,
    Row0123Part06.hi_sum,
    Row0123Part07.hi_sum,
    Row0123Part08.hi_sum,
    Row0123Part09.hi_sum,
    Row0123Part10.hi_sum,
    Row0123Part11.hi_sum,
    Row0123Part12.hi_sum,
    Row0123Part13.hi_sum,
    Row0123Part14.hi_sum,
    Row0123Part15.hi_sum,
    Row0123Part16.hi_sum,
    Row0123Part17.hi_sum,
    Row0123Part18.hi_sum,
    Row0123Part19.hi_sum,
    Row0123Part20.hi_sum,
    Row0123Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (122 : Fin 1000) = true := by
  have hlo : (rowAt (122 : Fin 1000).val).lo = 0xc8297b6a7eec52f0e86a59f127ef918d46c9a1c8a31645aa9e20c27896819a3f78a24775fdd32b39bf3dfbf0029ac03741765c9762304cee4cc78702f52b1269e2f6440f267908da4d9d63daf561e292f0dab80c7366416e4d5001ad5e33791360de36fd8063910fed3f79cbf5803ac53ff353f68e64b665439e96f3bea635be06d30c6e194b2117f98ac5c025a1c1a51e3583ae7e4c2442996af3d3533442cdbc591a12a1311a48a145698bbad3d5678bf730a086b155803ef360a6db9f4ed76a75bc8cab7c5646d645ab7252cf1b4d948e56a09f997dda7bf3c57a83bf6de626ec035d32137a74d12deef03232728ae4b19f395413bb7870103e537c4c20d1fa8226822c38d6235d076042bd502f97369e89daed7fcd39c08692f0012d388c0c5d0c9681113da04462709b1c4424bdbaa95234f6af11eb4172e09de5439ecda378dffaf08033b7e7650077f3d1509c22ce8c876d1aec71accfa4f077641bffb2b5d0ec3ab83bd7fc9edc14aad31bef7b6fcad2169ed0b2b39148846c49248c39a20554d4f7590cdf71d2d5cbf20137d258462bf6a168e67ca7c23be1c06ff1c5ac56abbc49e7cc2383d39c4e3a0bd17b := by decide +kernel
  have hden : bracketDen (focusAt (122 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc8297b6a7eec52f0e86a59f127ef918d46c9a1c8a31645aa9e20c27896819a3f78a24775fdd32b39bf3dfbf0029ac03741765c9762304cee4cc78702f52b1269e2f6440f267908da4d9d63daf561e292f0dab80c7366416e4d5001ad5e33791360de36fd8063910fed3f79cbf5803ac53ff353f68e64b665439e96f3bea635be06d30c6e194b2117f98ac5c025a1c1a51e3583ae7e4c2442996af3d3533442cdbc591a12a1311a48a145698bbad3d5678bf730a086b155803ef360a6db9f4ed76a75bc8cab7c5646d645ab7252cf1b4d948e56a09f997dda7bf3c57a83bf6de626ec035d32137a74d12deef03232728ae4b19f395413bb7870103e537c4c20d1fa8226822c38d6235d076042bd502f97369e89daed7fcd39c08692f0012d388c0c5d0c9681113da04462709b1c4424bdbaa95234f6af11eb4172e09de5439ecda378dffaf08033b7e7650077f3d1509c22ce8c876d1aec71accfa4f077641bffb2b5d0ec3ab83bd7fc9edc14aad31bef7b6fcad2169ed0b2b39148846c49248c39a20554d4f7590cdf71d2d5cbf20137d258462bf6a168e67ca7c23be1c06ff1c5ac56abbc49e7cc2383d39c4e3a0bd17b : ℤ) + 5 = 0xc8297b6a7eec52f0e86a59f127ef918d46c9a1c8a31645aa9e20c27896819a3f78a24775fdd32b39bf3dfbf0029ac03741765c9762304cee4cc78702f52b1269e2f6440f267908da4d9d63daf561e292f0dab80c7366416e4d5001ad5e33791360de36fd8063910fed3f79cbf5803ac53ff353f68e64b665439e96f3bea635be06d30c6e194b2117f98ac5c025a1c1a51e3583ae7e4c2442996af3d3533442cdbc591a12a1311a48a145698bbad3d5678bf730a086b155803ef360a6db9f4ed76a75bc8cab7c5646d645ab7252cf1b4d948e56a09f997dda7bf3c57a83bf6de626ec035d32137a74d12deef03232728ae4b19f395413bb7870103e537c4c20d1fa8226822c38d6235d076042bd502f97369e89daed7fcd39c08692f0012d388c0c5d0c9681113da04462709b1c4424bdbaa95234f6af11eb4172e09de5439ecda378dffaf08033b7e7650077f3d1509c22ce8c876d1aec71accfa4f077641bffb2b5d0ec3ab83bd7fc9edc14aad31bef7b6fcad2169ed0b2b39148846c49248c39a20554d4f7590cdf71d2d5cbf20137d258462bf6a168e67ca7c23be1c06ff1c5ac56abbc49e7cc2383d39c4e3a0bd180 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0123 :
    betaHardy (catalogLo (122 : Fin 1000)) * betaHardy (catalogHi (122 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
