import Fujii.HardyHigh.Row0160Part00
import Fujii.HardyHigh.Row0160Part01
import Fujii.HardyHigh.Row0160Part02
import Fujii.HardyHigh.Row0160Part03
import Fujii.HardyHigh.Row0160Part04
import Fujii.HardyHigh.Row0160Part05
import Fujii.HardyHigh.Row0160Part06
import Fujii.HardyHigh.Row0160Part07
import Fujii.HardyHigh.Row0160Part08
import Fujii.HardyHigh.Row0160Part09
import Fujii.HardyHigh.Row0160Part10
import Fujii.HardyHigh.Row0160Part11
import Fujii.HardyHigh.Row0160Part12
import Fujii.HardyHigh.Row0160Part13
import Fujii.HardyHigh.Row0160Part14
import Fujii.HardyHigh.Row0160Part15
import Fujii.HardyHigh.Row0160Part16
import Fujii.HardyHigh.Row0160Part17
import Fujii.HardyHigh.Row0160Part18
import Fujii.HardyHigh.Row0160Part19
import Fujii.HardyHigh.Row0160Part20
import Fujii.HardyHigh.Row0160Part21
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
  ⟨highNodesPart00, Row0160Part00.lo⟩,
  ⟨highNodesPart01, Row0160Part01.lo⟩,
  ⟨highNodesPart02, Row0160Part02.lo⟩,
  ⟨highNodesPart03, Row0160Part03.lo⟩,
  ⟨highNodesPart04, Row0160Part04.lo⟩,
  ⟨highNodesPart05, Row0160Part05.lo⟩,
  ⟨highNodesPart06, Row0160Part06.lo⟩,
  ⟨highNodesPart07, Row0160Part07.lo⟩,
  ⟨highNodesPart08, Row0160Part08.lo⟩,
  ⟨highNodesPart09, Row0160Part09.lo⟩,
  ⟨highNodesPart10, Row0160Part10.lo⟩,
  ⟨highNodesPart11, Row0160Part11.lo⟩,
  ⟨highNodesPart12, Row0160Part12.lo⟩,
  ⟨highNodesPart13, Row0160Part13.lo⟩,
  ⟨highNodesPart14, Row0160Part14.lo⟩,
  ⟨highNodesPart15, Row0160Part15.lo⟩,
  ⟨highNodesPart16, Row0160Part16.lo⟩,
  ⟨highNodesPart17, Row0160Part17.lo⟩,
  ⟨highNodesPart18, Row0160Part18.lo⟩,
  ⟨highNodesPart19, Row0160Part19.lo⟩,
  ⟨highNodesPart20, Row0160Part20.lo⟩,
  ⟨highNodesPart21, Row0160Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf6b95be66f08bd2415f9c8d29c82c5d8f4bc26457dc41f302b9fae42f96f87715ca20a09e787bdb39645e3edf8f031e9a5719b584605ede1cbc10af9808815d4781283cf168d350eedabbf0a1f799e146ef7a0fc8dbe1d33297cbc230b2820ba3c1326b3fd9cca27e438210b0baf026e4894c3aa2ee34a5bcbf6121d8a54211eecb35240621c02be5f6b92013802046557857e5319a702775cfc5cbaf493011b6a26c4c02e2c352b54f203709d7c1e5686c598052e4464bfc806af626793c0e5dceabc79deb7b9dffc8de6375e64bd50282195c61f5e90dae564278bf62ef59b59fc06c53b9b797478e3f7f6ff74aaeaa0b02357f4162ab77f3f88f50ff4c834980cc4fb0a67f366b8ddcfb99162ddebf5ac5e9169d56e6fe62c6b0f7afc33466bdfd66cb06f63281700a0ea8cff1df1e4f95e2f6e0c832b01a77b20293c94ba2d5c4bbb785f6c5ed2f67bbf157398be91567b6bba4b3a2c0a8165392b8b71f38c35b0e64285c0a7d88dbf663ad151299a324e03d1eddafc4701e35dd081bb42ac482615c533864173bfa0894fbe08324740beb3a7b4a8f89e3dd5b8881e59f2af88d5afe28954ea3801e230659c95cb32 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0160Part00.lo_sum,
    Row0160Part01.lo_sum,
    Row0160Part02.lo_sum,
    Row0160Part03.lo_sum,
    Row0160Part04.lo_sum,
    Row0160Part05.lo_sum,
    Row0160Part06.lo_sum,
    Row0160Part07.lo_sum,
    Row0160Part08.lo_sum,
    Row0160Part09.lo_sum,
    Row0160Part10.lo_sum,
    Row0160Part11.lo_sum,
    Row0160Part12.lo_sum,
    Row0160Part13.lo_sum,
    Row0160Part14.lo_sum,
    Row0160Part15.lo_sum,
    Row0160Part16.lo_sum,
    Row0160Part17.lo_sum,
    Row0160Part18.lo_sum,
    Row0160Part19.lo_sum,
    Row0160Part20.lo_sum,
    Row0160Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0160Part00.hi⟩,
  ⟨highNodesPart01, Row0160Part01.hi⟩,
  ⟨highNodesPart02, Row0160Part02.hi⟩,
  ⟨highNodesPart03, Row0160Part03.hi⟩,
  ⟨highNodesPart04, Row0160Part04.hi⟩,
  ⟨highNodesPart05, Row0160Part05.hi⟩,
  ⟨highNodesPart06, Row0160Part06.hi⟩,
  ⟨highNodesPart07, Row0160Part07.hi⟩,
  ⟨highNodesPart08, Row0160Part08.hi⟩,
  ⟨highNodesPart09, Row0160Part09.hi⟩,
  ⟨highNodesPart10, Row0160Part10.hi⟩,
  ⟨highNodesPart11, Row0160Part11.hi⟩,
  ⟨highNodesPart12, Row0160Part12.hi⟩,
  ⟨highNodesPart13, Row0160Part13.hi⟩,
  ⟨highNodesPart14, Row0160Part14.hi⟩,
  ⟨highNodesPart15, Row0160Part15.hi⟩,
  ⟨highNodesPart16, Row0160Part16.hi⟩,
  ⟨highNodesPart17, Row0160Part17.hi⟩,
  ⟨highNodesPart18, Row0160Part18.hi⟩,
  ⟨highNodesPart19, Row0160Part19.hi⟩,
  ⟨highNodesPart20, Row0160Part20.hi⟩,
  ⟨highNodesPart21, Row0160Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf6b95be66f08bd2415f9c8d29c82c5d8f4bc26457dc41f302b9fae42f96f87715ca20a09e787bdb39645e3edf8f031e9a5719b584605ede1cbc10af9808815d4781283cf168d350eedabbf0a1f799e146ef7a0fc8dbe1d33297cbc230b2820ba3c1326b3fd9cca27e438210b0baf026e4894c3aa2ee34a5bcbf6121d8a54211eecb35240621c02be5f6b92013802046557857e5319a702775cfc5cbaf493011b6a26c4c02e2c352b54f203709d7c1e5686c598052e4464bfc806af626793c0e5dceabc79deb7b9dffc8de6375e64bd50282195c61f5e90dae564278bf62ef59b59fc06c53b9b797478e3f7f6ff74aaeaa0b02357f4162ab77f3f88f50ff4c834980cc4fb0a67f366b8ddcfb99162ddebf5ac5e9169d56e6fe62c6b0f7afc33466bdfd66cb06f63281700a0ea8cff1df1e4f95e2f6e0c832b01a77b20293c94ba2d5c4bbb785f6c5ed2f67bbf157398be91567b6bba4b3a2c0a8165392b8b71f38c35b0e64285c0a7d88dbf663ad151299a324e03d1eddafc4701e35dd081bb42ac482615c533864173bfa0894fbe08324740beb3a7b4a8f89e3dd5b8881e59f2af88d5afe28954ea3801e230659c95cb37 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0160Part00.hi_sum,
    Row0160Part01.hi_sum,
    Row0160Part02.hi_sum,
    Row0160Part03.hi_sum,
    Row0160Part04.hi_sum,
    Row0160Part05.hi_sum,
    Row0160Part06.hi_sum,
    Row0160Part07.hi_sum,
    Row0160Part08.hi_sum,
    Row0160Part09.hi_sum,
    Row0160Part10.hi_sum,
    Row0160Part11.hi_sum,
    Row0160Part12.hi_sum,
    Row0160Part13.hi_sum,
    Row0160Part14.hi_sum,
    Row0160Part15.hi_sum,
    Row0160Part16.hi_sum,
    Row0160Part17.hi_sum,
    Row0160Part18.hi_sum,
    Row0160Part19.hi_sum,
    Row0160Part20.hi_sum,
    Row0160Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (159 : Fin 1000) = true := by
  have hlo : (rowAt (159 : Fin 1000).val).lo = 0xf6b95be66f08bd2415f9c8d29c82c5d8f4bc26457dc41f302b9fae42f96f87715ca20a09e787bdb39645e3edf8f031e9a5719b584605ede1cbc10af9808815d4781283cf168d350eedabbf0a1f799e146ef7a0fc8dbe1d33297cbc230b2820ba3c1326b3fd9cca27e438210b0baf026e4894c3aa2ee34a5bcbf6121d8a54211eecb35240621c02be5f6b92013802046557857e5319a702775cfc5cbaf493011b6a26c4c02e2c352b54f203709d7c1e5686c598052e4464bfc806af626793c0e5dceabc79deb7b9dffc8de6375e64bd50282195c61f5e90dae564278bf62ef59b59fc06c53b9b797478e3f7f6ff74aaeaa0b02357f4162ab77f3f88f50ff4c834980cc4fb0a67f366b8ddcfb99162ddebf5ac5e9169d56e6fe62c6b0f7afc33466bdfd66cb06f63281700a0ea8cff1df1e4f95e2f6e0c832b01a77b20293c94ba2d5c4bbb785f6c5ed2f67bbf157398be91567b6bba4b3a2c0a8165392b8b71f38c35b0e64285c0a7d88dbf663ad151299a324e03d1eddafc4701e35dd081bb42ac482615c533864173bfa0894fbe08324740beb3a7b4a8f89e3dd5b8881e59f2af88d5afe28954ea3801e230659c95cb32 := by decide +kernel
  have hden : bracketDen (focusAt (159 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf6b95be66f08bd2415f9c8d29c82c5d8f4bc26457dc41f302b9fae42f96f87715ca20a09e787bdb39645e3edf8f031e9a5719b584605ede1cbc10af9808815d4781283cf168d350eedabbf0a1f799e146ef7a0fc8dbe1d33297cbc230b2820ba3c1326b3fd9cca27e438210b0baf026e4894c3aa2ee34a5bcbf6121d8a54211eecb35240621c02be5f6b92013802046557857e5319a702775cfc5cbaf493011b6a26c4c02e2c352b54f203709d7c1e5686c598052e4464bfc806af626793c0e5dceabc79deb7b9dffc8de6375e64bd50282195c61f5e90dae564278bf62ef59b59fc06c53b9b797478e3f7f6ff74aaeaa0b02357f4162ab77f3f88f50ff4c834980cc4fb0a67f366b8ddcfb99162ddebf5ac5e9169d56e6fe62c6b0f7afc33466bdfd66cb06f63281700a0ea8cff1df1e4f95e2f6e0c832b01a77b20293c94ba2d5c4bbb785f6c5ed2f67bbf157398be91567b6bba4b3a2c0a8165392b8b71f38c35b0e64285c0a7d88dbf663ad151299a324e03d1eddafc4701e35dd081bb42ac482615c533864173bfa0894fbe08324740beb3a7b4a8f89e3dd5b8881e59f2af88d5afe28954ea3801e230659c95cb32 : ℤ) + 5 = 0xf6b95be66f08bd2415f9c8d29c82c5d8f4bc26457dc41f302b9fae42f96f87715ca20a09e787bdb39645e3edf8f031e9a5719b584605ede1cbc10af9808815d4781283cf168d350eedabbf0a1f799e146ef7a0fc8dbe1d33297cbc230b2820ba3c1326b3fd9cca27e438210b0baf026e4894c3aa2ee34a5bcbf6121d8a54211eecb35240621c02be5f6b92013802046557857e5319a702775cfc5cbaf493011b6a26c4c02e2c352b54f203709d7c1e5686c598052e4464bfc806af626793c0e5dceabc79deb7b9dffc8de6375e64bd50282195c61f5e90dae564278bf62ef59b59fc06c53b9b797478e3f7f6ff74aaeaa0b02357f4162ab77f3f88f50ff4c834980cc4fb0a67f366b8ddcfb99162ddebf5ac5e9169d56e6fe62c6b0f7afc33466bdfd66cb06f63281700a0ea8cff1df1e4f95e2f6e0c832b01a77b20293c94ba2d5c4bbb785f6c5ed2f67bbf157398be91567b6bba4b3a2c0a8165392b8b71f38c35b0e64285c0a7d88dbf663ad151299a324e03d1eddafc4701e35dd081bb42ac482615c533864173bfa0894fbe08324740beb3a7b4a8f89e3dd5b8881e59f2af88d5afe28954ea3801e230659c95cb37 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0160 :
    betaHardy (catalogLo (159 : Fin 1000)) * betaHardy (catalogHi (159 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
