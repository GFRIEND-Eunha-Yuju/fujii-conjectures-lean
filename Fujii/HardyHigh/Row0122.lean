import Fujii.HardyHigh.Row0122Part00
import Fujii.HardyHigh.Row0122Part01
import Fujii.HardyHigh.Row0122Part02
import Fujii.HardyHigh.Row0122Part03
import Fujii.HardyHigh.Row0122Part04
import Fujii.HardyHigh.Row0122Part05
import Fujii.HardyHigh.Row0122Part06
import Fujii.HardyHigh.Row0122Part07
import Fujii.HardyHigh.Row0122Part08
import Fujii.HardyHigh.Row0122Part09
import Fujii.HardyHigh.Row0122Part10
import Fujii.HardyHigh.Row0122Part11
import Fujii.HardyHigh.Row0122Part12
import Fujii.HardyHigh.Row0122Part13
import Fujii.HardyHigh.Row0122Part14
import Fujii.HardyHigh.Row0122Part15
import Fujii.HardyHigh.Row0122Part16
import Fujii.HardyHigh.Row0122Part17
import Fujii.HardyHigh.Row0122Part18
import Fujii.HardyHigh.Row0122Part19
import Fujii.HardyHigh.Row0122Part20
import Fujii.HardyHigh.Row0122Part21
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
  ⟨highNodesPart00, Row0122Part00.lo⟩,
  ⟨highNodesPart01, Row0122Part01.lo⟩,
  ⟨highNodesPart02, Row0122Part02.lo⟩,
  ⟨highNodesPart03, Row0122Part03.lo⟩,
  ⟨highNodesPart04, Row0122Part04.lo⟩,
  ⟨highNodesPart05, Row0122Part05.lo⟩,
  ⟨highNodesPart06, Row0122Part06.lo⟩,
  ⟨highNodesPart07, Row0122Part07.lo⟩,
  ⟨highNodesPart08, Row0122Part08.lo⟩,
  ⟨highNodesPart09, Row0122Part09.lo⟩,
  ⟨highNodesPart10, Row0122Part10.lo⟩,
  ⟨highNodesPart11, Row0122Part11.lo⟩,
  ⟨highNodesPart12, Row0122Part12.lo⟩,
  ⟨highNodesPart13, Row0122Part13.lo⟩,
  ⟨highNodesPart14, Row0122Part14.lo⟩,
  ⟨highNodesPart15, Row0122Part15.lo⟩,
  ⟨highNodesPart16, Row0122Part16.lo⟩,
  ⟨highNodesPart17, Row0122Part17.lo⟩,
  ⟨highNodesPart18, Row0122Part18.lo⟩,
  ⟨highNodesPart19, Row0122Part19.lo⟩,
  ⟨highNodesPart20, Row0122Part20.lo⟩,
  ⟨highNodesPart21, Row0122Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc6ce75319fc4bbb844b63f950f65fea5829ad6bb4dcfcd7e0a20dccb352630d134a6213284e046cab444f8bd92ed06d5c5ef73f036ee4daf4ae4cde468b347afb0bf80fbf293bf3fd706cfdb2a4de9badd4405137cd1afb948171888a5ee69a77a2f11569723943ecd24a7df38eb273949ae62102abb62d6158f21d0d1acce86a3b6d4afa34cacf38687b682b6d5c9fd48e728f2160fbdf106b4eee0ca463af46325a10343a93e5cd597147ffcd09682e428455632708a9f9e8bd62aeb39894e3c2244bd07a398fcd59e43f082ddcefdce3b1d5cdea01b76027de4dbcc5c5c141295fd103b38b3232b35d1e8d6a3ceaf166cde5a577124db053705d35a37c65445c547963d0a9115f4feaf71877543e89c7fe2a0f6ee2c828ddee832084bdfaab0658542300a61c16f06c690df4fe09080b755a59d9e51998c5c029699d8b7d624f24504ccc534ca032e4d4b422980363b28b0b53bae7ab811d3feb8082dd81a73ea9d2cfd5dca023a30ccc6afb13d40e9e909f7860a0a5860d89ec7e54606872d36bb518a80d26effaaaea301a120ae0cf6e1a6fdca3d3c28efd3522a337c4593fe17baeadedcaf3a50b1391a06b0b841 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0122Part00.lo_sum,
    Row0122Part01.lo_sum,
    Row0122Part02.lo_sum,
    Row0122Part03.lo_sum,
    Row0122Part04.lo_sum,
    Row0122Part05.lo_sum,
    Row0122Part06.lo_sum,
    Row0122Part07.lo_sum,
    Row0122Part08.lo_sum,
    Row0122Part09.lo_sum,
    Row0122Part10.lo_sum,
    Row0122Part11.lo_sum,
    Row0122Part12.lo_sum,
    Row0122Part13.lo_sum,
    Row0122Part14.lo_sum,
    Row0122Part15.lo_sum,
    Row0122Part16.lo_sum,
    Row0122Part17.lo_sum,
    Row0122Part18.lo_sum,
    Row0122Part19.lo_sum,
    Row0122Part20.lo_sum,
    Row0122Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0122Part00.hi⟩,
  ⟨highNodesPart01, Row0122Part01.hi⟩,
  ⟨highNodesPart02, Row0122Part02.hi⟩,
  ⟨highNodesPart03, Row0122Part03.hi⟩,
  ⟨highNodesPart04, Row0122Part04.hi⟩,
  ⟨highNodesPart05, Row0122Part05.hi⟩,
  ⟨highNodesPart06, Row0122Part06.hi⟩,
  ⟨highNodesPart07, Row0122Part07.hi⟩,
  ⟨highNodesPart08, Row0122Part08.hi⟩,
  ⟨highNodesPart09, Row0122Part09.hi⟩,
  ⟨highNodesPart10, Row0122Part10.hi⟩,
  ⟨highNodesPart11, Row0122Part11.hi⟩,
  ⟨highNodesPart12, Row0122Part12.hi⟩,
  ⟨highNodesPart13, Row0122Part13.hi⟩,
  ⟨highNodesPart14, Row0122Part14.hi⟩,
  ⟨highNodesPart15, Row0122Part15.hi⟩,
  ⟨highNodesPart16, Row0122Part16.hi⟩,
  ⟨highNodesPart17, Row0122Part17.hi⟩,
  ⟨highNodesPart18, Row0122Part18.hi⟩,
  ⟨highNodesPart19, Row0122Part19.hi⟩,
  ⟨highNodesPart20, Row0122Part20.hi⟩,
  ⟨highNodesPart21, Row0122Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc6ce75319fc4bbb844b63f950f65fea5829ad6bb4dcfcd7e0a20dccb352630d134a6213284e046cab444f8bd92ed06d5c5ef73f036ee4daf4ae4cde468b347afb0bf80fbf293bf3fd706cfdb2a4de9badd4405137cd1afb948171888a5ee69a77a2f11569723943ecd24a7df38eb273949ae62102abb62d6158f21d0d1acce86a3b6d4afa34cacf38687b682b6d5c9fd48e728f2160fbdf106b4eee0ca463af46325a10343a93e5cd597147ffcd09682e428455632708a9f9e8bd62aeb39894e3c2244bd07a398fcd59e43f082ddcefdce3b1d5cdea01b76027de4dbcc5c5c141295fd103b38b3232b35d1e8d6a3ceaf166cde5a577124db053705d35a37c65445c547963d0a9115f4feaf71877543e89c7fe2a0f6ee2c828ddee832084bdfaab0658542300a61c16f06c690df4fe09080b755a59d9e51998c5c029699d8b7d624f24504ccc534ca032e4d4b422980363b28b0b53bae7ab811d3feb8082dd81a73ea9d2cfd5dca023a30ccc6afb13d40e9e909f7860a0a5860d89ec7e54606872d36bb518a80d26effaaaea301a120ae0cf6e1a6fdca3d3c28efd3522a337c4593fe17baeadedcaf3a50b1391a06b0b846 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0122Part00.hi_sum,
    Row0122Part01.hi_sum,
    Row0122Part02.hi_sum,
    Row0122Part03.hi_sum,
    Row0122Part04.hi_sum,
    Row0122Part05.hi_sum,
    Row0122Part06.hi_sum,
    Row0122Part07.hi_sum,
    Row0122Part08.hi_sum,
    Row0122Part09.hi_sum,
    Row0122Part10.hi_sum,
    Row0122Part11.hi_sum,
    Row0122Part12.hi_sum,
    Row0122Part13.hi_sum,
    Row0122Part14.hi_sum,
    Row0122Part15.hi_sum,
    Row0122Part16.hi_sum,
    Row0122Part17.hi_sum,
    Row0122Part18.hi_sum,
    Row0122Part19.hi_sum,
    Row0122Part20.hi_sum,
    Row0122Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (121 : Fin 1000) = true := by
  have hlo : (rowAt (121 : Fin 1000).val).lo = 0xc6ce75319fc4bbb844b63f950f65fea5829ad6bb4dcfcd7e0a20dccb352630d134a6213284e046cab444f8bd92ed06d5c5ef73f036ee4daf4ae4cde468b347afb0bf80fbf293bf3fd706cfdb2a4de9badd4405137cd1afb948171888a5ee69a77a2f11569723943ecd24a7df38eb273949ae62102abb62d6158f21d0d1acce86a3b6d4afa34cacf38687b682b6d5c9fd48e728f2160fbdf106b4eee0ca463af46325a10343a93e5cd597147ffcd09682e428455632708a9f9e8bd62aeb39894e3c2244bd07a398fcd59e43f082ddcefdce3b1d5cdea01b76027de4dbcc5c5c141295fd103b38b3232b35d1e8d6a3ceaf166cde5a577124db053705d35a37c65445c547963d0a9115f4feaf71877543e89c7fe2a0f6ee2c828ddee832084bdfaab0658542300a61c16f06c690df4fe09080b755a59d9e51998c5c029699d8b7d624f24504ccc534ca032e4d4b422980363b28b0b53bae7ab811d3feb8082dd81a73ea9d2cfd5dca023a30ccc6afb13d40e9e909f7860a0a5860d89ec7e54606872d36bb518a80d26effaaaea301a120ae0cf6e1a6fdca3d3c28efd3522a337c4593fe17baeadedcaf3a50b1391a06b0b841 := by decide +kernel
  have hden : bracketDen (focusAt (121 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc6ce75319fc4bbb844b63f950f65fea5829ad6bb4dcfcd7e0a20dccb352630d134a6213284e046cab444f8bd92ed06d5c5ef73f036ee4daf4ae4cde468b347afb0bf80fbf293bf3fd706cfdb2a4de9badd4405137cd1afb948171888a5ee69a77a2f11569723943ecd24a7df38eb273949ae62102abb62d6158f21d0d1acce86a3b6d4afa34cacf38687b682b6d5c9fd48e728f2160fbdf106b4eee0ca463af46325a10343a93e5cd597147ffcd09682e428455632708a9f9e8bd62aeb39894e3c2244bd07a398fcd59e43f082ddcefdce3b1d5cdea01b76027de4dbcc5c5c141295fd103b38b3232b35d1e8d6a3ceaf166cde5a577124db053705d35a37c65445c547963d0a9115f4feaf71877543e89c7fe2a0f6ee2c828ddee832084bdfaab0658542300a61c16f06c690df4fe09080b755a59d9e51998c5c029699d8b7d624f24504ccc534ca032e4d4b422980363b28b0b53bae7ab811d3feb8082dd81a73ea9d2cfd5dca023a30ccc6afb13d40e9e909f7860a0a5860d89ec7e54606872d36bb518a80d26effaaaea301a120ae0cf6e1a6fdca3d3c28efd3522a337c4593fe17baeadedcaf3a50b1391a06b0b841 : ℤ) + 5 = 0xc6ce75319fc4bbb844b63f950f65fea5829ad6bb4dcfcd7e0a20dccb352630d134a6213284e046cab444f8bd92ed06d5c5ef73f036ee4daf4ae4cde468b347afb0bf80fbf293bf3fd706cfdb2a4de9badd4405137cd1afb948171888a5ee69a77a2f11569723943ecd24a7df38eb273949ae62102abb62d6158f21d0d1acce86a3b6d4afa34cacf38687b682b6d5c9fd48e728f2160fbdf106b4eee0ca463af46325a10343a93e5cd597147ffcd09682e428455632708a9f9e8bd62aeb39894e3c2244bd07a398fcd59e43f082ddcefdce3b1d5cdea01b76027de4dbcc5c5c141295fd103b38b3232b35d1e8d6a3ceaf166cde5a577124db053705d35a37c65445c547963d0a9115f4feaf71877543e89c7fe2a0f6ee2c828ddee832084bdfaab0658542300a61c16f06c690df4fe09080b755a59d9e51998c5c029699d8b7d624f24504ccc534ca032e4d4b422980363b28b0b53bae7ab811d3feb8082dd81a73ea9d2cfd5dca023a30ccc6afb13d40e9e909f7860a0a5860d89ec7e54606872d36bb518a80d26effaaaea301a120ae0cf6e1a6fdca3d3c28efd3522a337c4593fe17baeadedcaf3a50b1391a06b0b846 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0122 :
    betaHardy (catalogLo (121 : Fin 1000)) * betaHardy (catalogHi (121 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
