import Fujii.HardyHigh.Row0001Part00
import Fujii.HardyHigh.Row0001Part01
import Fujii.HardyHigh.Row0001Part02
import Fujii.HardyHigh.Row0001Part03
import Fujii.HardyHigh.Row0001Part04
import Fujii.HardyHigh.Row0001Part05
import Fujii.HardyHigh.Row0001Part06
import Fujii.HardyHigh.Row0001Part07
import Fujii.HardyHigh.Row0001Part08
import Fujii.HardyHigh.Row0001Part09
import Fujii.HardyHigh.Row0001Part10
import Fujii.HardyHigh.Row0001Part11
import Fujii.HardyHigh.Row0001Part12
import Fujii.HardyHigh.Row0001Part13
import Fujii.HardyHigh.Row0001Part14
import Fujii.HardyHigh.Row0001Part15
import Fujii.HardyHigh.Row0001Part16
import Fujii.HardyHigh.Row0001Part17
import Fujii.HardyHigh.Row0001Part18
import Fujii.HardyHigh.Row0001Part19
import Fujii.HardyHigh.Row0001Part20
import Fujii.HardyHigh.Row0001Part21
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
  ⟨highNodesPart00, Row0001Part00.lo⟩,
  ⟨highNodesPart01, Row0001Part01.lo⟩,
  ⟨highNodesPart02, Row0001Part02.lo⟩,
  ⟨highNodesPart03, Row0001Part03.lo⟩,
  ⟨highNodesPart04, Row0001Part04.lo⟩,
  ⟨highNodesPart05, Row0001Part05.lo⟩,
  ⟨highNodesPart06, Row0001Part06.lo⟩,
  ⟨highNodesPart07, Row0001Part07.lo⟩,
  ⟨highNodesPart08, Row0001Part08.lo⟩,
  ⟨highNodesPart09, Row0001Part09.lo⟩,
  ⟨highNodesPart10, Row0001Part10.lo⟩,
  ⟨highNodesPart11, Row0001Part11.lo⟩,
  ⟨highNodesPart12, Row0001Part12.lo⟩,
  ⟨highNodesPart13, Row0001Part13.lo⟩,
  ⟨highNodesPart14, Row0001Part14.lo⟩,
  ⟨highNodesPart15, Row0001Part15.lo⟩,
  ⟨highNodesPart16, Row0001Part16.lo⟩,
  ⟨highNodesPart17, Row0001Part17.lo⟩,
  ⟨highNodesPart18, Row0001Part18.lo⟩,
  ⟨highNodesPart19, Row0001Part19.lo⟩,
  ⟨highNodesPart20, Row0001Part20.lo⟩,
  ⟨highNodesPart21, Row0001Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6055ce84c902dc5405961459d6e3e02c0a77d482d2d8d69f60818d9c615f2036b7aa898f85a3f417637a1ab632ec24bf2331d845a0833666a9df3573a8ca62b58a32ae827a5ae7b99dbe0f3a20350f42af07ec201ab3b71fe1dbd0709e6905681b38e83795d53b4e35cfae36c6fdb42f135acab5777e479277e04ba785c15de670ce13bfcc188f98bd089562eb969fe87815a0915858395e0b12660309fe48f9b2644421963741a2b15ced9d49d12dc27cda62d197daf17ee1d2d0f5440d12cb24ad8eaa389df5fa9646932d88049586ba78ae883c7911ea902505651f196527f3f029d9752dbefef7bd9aee4e6733922d68ad95f14e2ecb90ffed9395433eeaea4fea4767beea1e5a238d5b4718b81e36a479fae5cd03678174d0562cbf20b39e53e4c0ab4f55e174748c19423b427317649fbe33ec5a577eac3c1d3e0068a4fde7160ae0fede80a71f276c4a9a9103e52f64f827338613b7b77a0a62bba71c1b89e0f9edf18bfde17fb90728860243d9c096604b9b5deb09ec1a724af17074c2489e3d307eb76b47cbae30865d1abad1c943aa91e2b771022542077f48ca6eb4126b24efb09523f555f25316182bb34 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0001Part00.lo_sum,
    Row0001Part01.lo_sum,
    Row0001Part02.lo_sum,
    Row0001Part03.lo_sum,
    Row0001Part04.lo_sum,
    Row0001Part05.lo_sum,
    Row0001Part06.lo_sum,
    Row0001Part07.lo_sum,
    Row0001Part08.lo_sum,
    Row0001Part09.lo_sum,
    Row0001Part10.lo_sum,
    Row0001Part11.lo_sum,
    Row0001Part12.lo_sum,
    Row0001Part13.lo_sum,
    Row0001Part14.lo_sum,
    Row0001Part15.lo_sum,
    Row0001Part16.lo_sum,
    Row0001Part17.lo_sum,
    Row0001Part18.lo_sum,
    Row0001Part19.lo_sum,
    Row0001Part20.lo_sum,
    Row0001Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0001Part00.hi⟩,
  ⟨highNodesPart01, Row0001Part01.hi⟩,
  ⟨highNodesPart02, Row0001Part02.hi⟩,
  ⟨highNodesPart03, Row0001Part03.hi⟩,
  ⟨highNodesPart04, Row0001Part04.hi⟩,
  ⟨highNodesPart05, Row0001Part05.hi⟩,
  ⟨highNodesPart06, Row0001Part06.hi⟩,
  ⟨highNodesPart07, Row0001Part07.hi⟩,
  ⟨highNodesPart08, Row0001Part08.hi⟩,
  ⟨highNodesPart09, Row0001Part09.hi⟩,
  ⟨highNodesPart10, Row0001Part10.hi⟩,
  ⟨highNodesPart11, Row0001Part11.hi⟩,
  ⟨highNodesPart12, Row0001Part12.hi⟩,
  ⟨highNodesPart13, Row0001Part13.hi⟩,
  ⟨highNodesPart14, Row0001Part14.hi⟩,
  ⟨highNodesPart15, Row0001Part15.hi⟩,
  ⟨highNodesPart16, Row0001Part16.hi⟩,
  ⟨highNodesPart17, Row0001Part17.hi⟩,
  ⟨highNodesPart18, Row0001Part18.hi⟩,
  ⟨highNodesPart19, Row0001Part19.hi⟩,
  ⟨highNodesPart20, Row0001Part20.hi⟩,
  ⟨highNodesPart21, Row0001Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6055ce84c902dc5405961459d6e3e02c0a77d482d2d8d69f60818d9c615f2036b7aa898f85a3f417637a1ab632ec24bf2331d845a0833666a9df3573a8ca62b58a32ae827a5ae7b99dbe0f3a20350f42af07ec201ab3b71fe1dbd0709e6905681b38e83795d53b4e35cfae36c6fdb42f135acab5777e479277e04ba785c15de670ce13bfcc188f98bd089562eb969fe87815a0915858395e0b12660309fe48f9b2644421963741a2b15ced9d49d12dc27cda62d197daf17ee1d2d0f5440d12cb24ad8eaa389df5fa9646932d88049586ba78ae883c7911ea902505651f196527f3f029d9752dbefef7bd9aee4e6733922d68ad95f14e2ecb90ffed9395433eeaea4fea4767beea1e5a238d5b4718b81e36a479fae5cd03678174d0562cbf20b39e53e4c0ab4f55e174748c19423b427317649fbe33ec5a577eac3c1d3e0068a4fde7160ae0fede80a71f276c4a9a9103e52f64f827338613b7b77a0a62bba71c1b89e0f9edf18bfde17fb90728860243d9c096604b9b5deb09ec1a724af17074c2489e3d307eb76b47cbae30865d1abad1c943aa91e2b771022542077f48ca6eb4126b24efb09523f555f25316182bb39 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0001Part00.hi_sum,
    Row0001Part01.hi_sum,
    Row0001Part02.hi_sum,
    Row0001Part03.hi_sum,
    Row0001Part04.hi_sum,
    Row0001Part05.hi_sum,
    Row0001Part06.hi_sum,
    Row0001Part07.hi_sum,
    Row0001Part08.hi_sum,
    Row0001Part09.hi_sum,
    Row0001Part10.hi_sum,
    Row0001Part11.hi_sum,
    Row0001Part12.hi_sum,
    Row0001Part13.hi_sum,
    Row0001Part14.hi_sum,
    Row0001Part15.hi_sum,
    Row0001Part16.hi_sum,
    Row0001Part17.hi_sum,
    Row0001Part18.hi_sum,
    Row0001Part19.hi_sum,
    Row0001Part20.hi_sum,
    Row0001Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (0 : Fin 1000) = true := by
  have hlo : (rowAt (0 : Fin 1000).val).lo = 0x6055ce84c902dc5405961459d6e3e02c0a77d482d2d8d69f60818d9c615f2036b7aa898f85a3f417637a1ab632ec24bf2331d845a0833666a9df3573a8ca62b58a32ae827a5ae7b99dbe0f3a20350f42af07ec201ab3b71fe1dbd0709e6905681b38e83795d53b4e35cfae36c6fdb42f135acab5777e479277e04ba785c15de670ce13bfcc188f98bd089562eb969fe87815a0915858395e0b12660309fe48f9b2644421963741a2b15ced9d49d12dc27cda62d197daf17ee1d2d0f5440d12cb24ad8eaa389df5fa9646932d88049586ba78ae883c7911ea902505651f196527f3f029d9752dbefef7bd9aee4e6733922d68ad95f14e2ecb90ffed9395433eeaea4fea4767beea1e5a238d5b4718b81e36a479fae5cd03678174d0562cbf20b39e53e4c0ab4f55e174748c19423b427317649fbe33ec5a577eac3c1d3e0068a4fde7160ae0fede80a71f276c4a9a9103e52f64f827338613b7b77a0a62bba71c1b89e0f9edf18bfde17fb90728860243d9c096604b9b5deb09ec1a724af17074c2489e3d307eb76b47cbae30865d1abad1c943aa91e2b771022542077f48ca6eb4126b24efb09523f555f25316182bb34 := by decide +kernel
  have hden : bracketDen (focusAt (0 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6055ce84c902dc5405961459d6e3e02c0a77d482d2d8d69f60818d9c615f2036b7aa898f85a3f417637a1ab632ec24bf2331d845a0833666a9df3573a8ca62b58a32ae827a5ae7b99dbe0f3a20350f42af07ec201ab3b71fe1dbd0709e6905681b38e83795d53b4e35cfae36c6fdb42f135acab5777e479277e04ba785c15de670ce13bfcc188f98bd089562eb969fe87815a0915858395e0b12660309fe48f9b2644421963741a2b15ced9d49d12dc27cda62d197daf17ee1d2d0f5440d12cb24ad8eaa389df5fa9646932d88049586ba78ae883c7911ea902505651f196527f3f029d9752dbefef7bd9aee4e6733922d68ad95f14e2ecb90ffed9395433eeaea4fea4767beea1e5a238d5b4718b81e36a479fae5cd03678174d0562cbf20b39e53e4c0ab4f55e174748c19423b427317649fbe33ec5a577eac3c1d3e0068a4fde7160ae0fede80a71f276c4a9a9103e52f64f827338613b7b77a0a62bba71c1b89e0f9edf18bfde17fb90728860243d9c096604b9b5deb09ec1a724af17074c2489e3d307eb76b47cbae30865d1abad1c943aa91e2b771022542077f48ca6eb4126b24efb09523f555f25316182bb34 : ℤ) + 5 = 0x6055ce84c902dc5405961459d6e3e02c0a77d482d2d8d69f60818d9c615f2036b7aa898f85a3f417637a1ab632ec24bf2331d845a0833666a9df3573a8ca62b58a32ae827a5ae7b99dbe0f3a20350f42af07ec201ab3b71fe1dbd0709e6905681b38e83795d53b4e35cfae36c6fdb42f135acab5777e479277e04ba785c15de670ce13bfcc188f98bd089562eb969fe87815a0915858395e0b12660309fe48f9b2644421963741a2b15ced9d49d12dc27cda62d197daf17ee1d2d0f5440d12cb24ad8eaa389df5fa9646932d88049586ba78ae883c7911ea902505651f196527f3f029d9752dbefef7bd9aee4e6733922d68ad95f14e2ecb90ffed9395433eeaea4fea4767beea1e5a238d5b4718b81e36a479fae5cd03678174d0562cbf20b39e53e4c0ab4f55e174748c19423b427317649fbe33ec5a577eac3c1d3e0068a4fde7160ae0fede80a71f276c4a9a9103e52f64f827338613b7b77a0a62bba71c1b89e0f9edf18bfde17fb90728860243d9c096604b9b5deb09ec1a724af17074c2489e3d307eb76b47cbae30865d1abad1c943aa91e2b771022542077f48ca6eb4126b24efb09523f555f25316182bb39 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0001 :
    betaHardy (catalogLo (0 : Fin 1000)) * betaHardy (catalogHi (0 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
