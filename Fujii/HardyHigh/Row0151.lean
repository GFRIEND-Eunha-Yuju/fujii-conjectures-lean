import Fujii.HardyHigh.Row0151Part00
import Fujii.HardyHigh.Row0151Part01
import Fujii.HardyHigh.Row0151Part02
import Fujii.HardyHigh.Row0151Part03
import Fujii.HardyHigh.Row0151Part04
import Fujii.HardyHigh.Row0151Part05
import Fujii.HardyHigh.Row0151Part06
import Fujii.HardyHigh.Row0151Part07
import Fujii.HardyHigh.Row0151Part08
import Fujii.HardyHigh.Row0151Part09
import Fujii.HardyHigh.Row0151Part10
import Fujii.HardyHigh.Row0151Part11
import Fujii.HardyHigh.Row0151Part12
import Fujii.HardyHigh.Row0151Part13
import Fujii.HardyHigh.Row0151Part14
import Fujii.HardyHigh.Row0151Part15
import Fujii.HardyHigh.Row0151Part16
import Fujii.HardyHigh.Row0151Part17
import Fujii.HardyHigh.Row0151Part18
import Fujii.HardyHigh.Row0151Part19
import Fujii.HardyHigh.Row0151Part20
import Fujii.HardyHigh.Row0151Part21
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
  ⟨highNodesPart00, Row0151Part00.lo⟩,
  ⟨highNodesPart01, Row0151Part01.lo⟩,
  ⟨highNodesPart02, Row0151Part02.lo⟩,
  ⟨highNodesPart03, Row0151Part03.lo⟩,
  ⟨highNodesPart04, Row0151Part04.lo⟩,
  ⟨highNodesPart05, Row0151Part05.lo⟩,
  ⟨highNodesPart06, Row0151Part06.lo⟩,
  ⟨highNodesPart07, Row0151Part07.lo⟩,
  ⟨highNodesPart08, Row0151Part08.lo⟩,
  ⟨highNodesPart09, Row0151Part09.lo⟩,
  ⟨highNodesPart10, Row0151Part10.lo⟩,
  ⟨highNodesPart11, Row0151Part11.lo⟩,
  ⟨highNodesPart12, Row0151Part12.lo⟩,
  ⟨highNodesPart13, Row0151Part13.lo⟩,
  ⟨highNodesPart14, Row0151Part14.lo⟩,
  ⟨highNodesPart15, Row0151Part15.lo⟩,
  ⟨highNodesPart16, Row0151Part16.lo⟩,
  ⟨highNodesPart17, Row0151Part17.lo⟩,
  ⟨highNodesPart18, Row0151Part18.lo⟩,
  ⟨highNodesPart19, Row0151Part19.lo⟩,
  ⟨highNodesPart20, Row0151Part20.lo⟩,
  ⟨highNodesPart21, Row0151Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xebd6126ef25a9a4e93276aed2968594655d7ac209a0cb92b49655e318e5e29ce6ae368b88120c6f1a9d38f2ad623df75fb86de92f2b8031e3542ad6ad96b5add48d97832e59556f4d38b361724af19df5bfb4ea978a5049c3d5bb61d7ad230770369323835e724aad9be0967ec82ea24968ad79384bca8b4dc242e2e457f59e686e623a65164b2232cabdfa5a50c2465d313391a77461c23e42cd01398d08099a65af70ea6858c9974357fa931a822f43183f4604aab5ea20fe464ab6c2a15f0239bf500cbd2718c5ba2c2de8157bafec506ec1f7ff4fe281094e602f43bf009b5f9d8da5176ca6ed268e6e8b525d49d58d22d34b5a7c2bbace1331ad71e254603e4bd57b38d4da3d20cc89dd60377123cbb1a745ea4d211a4f4bd8d58da93ae692091104b68d4d701fbac0c6034062994ac0edc81aba37543211ddecb9260cd87ad9c3c1b6dc90dbe678f4340066a46f0dee2b65d5e693bb6c2986aa795547a4baf7de0db098ecec5d0b547af835564d99f8e7eaf7dff5ddb3b01af14ee3ce43442758b623dd4cce115673aa5e63b6abf9cd67952d2d7728c4382f67dc3827d1d8faf0f2ae833161d87a6d8776ea36899 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0151Part00.lo_sum,
    Row0151Part01.lo_sum,
    Row0151Part02.lo_sum,
    Row0151Part03.lo_sum,
    Row0151Part04.lo_sum,
    Row0151Part05.lo_sum,
    Row0151Part06.lo_sum,
    Row0151Part07.lo_sum,
    Row0151Part08.lo_sum,
    Row0151Part09.lo_sum,
    Row0151Part10.lo_sum,
    Row0151Part11.lo_sum,
    Row0151Part12.lo_sum,
    Row0151Part13.lo_sum,
    Row0151Part14.lo_sum,
    Row0151Part15.lo_sum,
    Row0151Part16.lo_sum,
    Row0151Part17.lo_sum,
    Row0151Part18.lo_sum,
    Row0151Part19.lo_sum,
    Row0151Part20.lo_sum,
    Row0151Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0151Part00.hi⟩,
  ⟨highNodesPart01, Row0151Part01.hi⟩,
  ⟨highNodesPart02, Row0151Part02.hi⟩,
  ⟨highNodesPart03, Row0151Part03.hi⟩,
  ⟨highNodesPart04, Row0151Part04.hi⟩,
  ⟨highNodesPart05, Row0151Part05.hi⟩,
  ⟨highNodesPart06, Row0151Part06.hi⟩,
  ⟨highNodesPart07, Row0151Part07.hi⟩,
  ⟨highNodesPart08, Row0151Part08.hi⟩,
  ⟨highNodesPart09, Row0151Part09.hi⟩,
  ⟨highNodesPart10, Row0151Part10.hi⟩,
  ⟨highNodesPart11, Row0151Part11.hi⟩,
  ⟨highNodesPart12, Row0151Part12.hi⟩,
  ⟨highNodesPart13, Row0151Part13.hi⟩,
  ⟨highNodesPart14, Row0151Part14.hi⟩,
  ⟨highNodesPart15, Row0151Part15.hi⟩,
  ⟨highNodesPart16, Row0151Part16.hi⟩,
  ⟨highNodesPart17, Row0151Part17.hi⟩,
  ⟨highNodesPart18, Row0151Part18.hi⟩,
  ⟨highNodesPart19, Row0151Part19.hi⟩,
  ⟨highNodesPart20, Row0151Part20.hi⟩,
  ⟨highNodesPart21, Row0151Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xebd6126ef25a9a4e93276aed2968594655d7ac209a0cb92b49655e318e5e29ce6ae368b88120c6f1a9d38f2ad623df75fb86de92f2b8031e3542ad6ad96b5add48d97832e59556f4d38b361724af19df5bfb4ea978a5049c3d5bb61d7ad230770369323835e724aad9be0967ec82ea24968ad79384bca8b4dc242e2e457f59e686e623a65164b2232cabdfa5a50c2465d313391a77461c23e42cd01398d08099a65af70ea6858c9974357fa931a822f43183f4604aab5ea20fe464ab6c2a15f0239bf500cbd2718c5ba2c2de8157bafec506ec1f7ff4fe281094e602f43bf009b5f9d8da5176ca6ed268e6e8b525d49d58d22d34b5a7c2bbace1331ad71e254603e4bd57b38d4da3d20cc89dd60377123cbb1a745ea4d211a4f4bd8d58da93ae692091104b68d4d701fbac0c6034062994ac0edc81aba37543211ddecb9260cd87ad9c3c1b6dc90dbe678f4340066a46f0dee2b65d5e693bb6c2986aa795547a4baf7de0db098ecec5d0b547af835564d99f8e7eaf7dff5ddb3b01af14ee3ce43442758b623dd4cce115673aa5e63b6abf9cd67952d2d7728c4382f67dc3827d1d8faf0f2ae833161d87a6d8776ea3689e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0151Part00.hi_sum,
    Row0151Part01.hi_sum,
    Row0151Part02.hi_sum,
    Row0151Part03.hi_sum,
    Row0151Part04.hi_sum,
    Row0151Part05.hi_sum,
    Row0151Part06.hi_sum,
    Row0151Part07.hi_sum,
    Row0151Part08.hi_sum,
    Row0151Part09.hi_sum,
    Row0151Part10.hi_sum,
    Row0151Part11.hi_sum,
    Row0151Part12.hi_sum,
    Row0151Part13.hi_sum,
    Row0151Part14.hi_sum,
    Row0151Part15.hi_sum,
    Row0151Part16.hi_sum,
    Row0151Part17.hi_sum,
    Row0151Part18.hi_sum,
    Row0151Part19.hi_sum,
    Row0151Part20.hi_sum,
    Row0151Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (150 : Fin 1000) = true := by
  have hlo : (rowAt (150 : Fin 1000).val).lo = 0xebd6126ef25a9a4e93276aed2968594655d7ac209a0cb92b49655e318e5e29ce6ae368b88120c6f1a9d38f2ad623df75fb86de92f2b8031e3542ad6ad96b5add48d97832e59556f4d38b361724af19df5bfb4ea978a5049c3d5bb61d7ad230770369323835e724aad9be0967ec82ea24968ad79384bca8b4dc242e2e457f59e686e623a65164b2232cabdfa5a50c2465d313391a77461c23e42cd01398d08099a65af70ea6858c9974357fa931a822f43183f4604aab5ea20fe464ab6c2a15f0239bf500cbd2718c5ba2c2de8157bafec506ec1f7ff4fe281094e602f43bf009b5f9d8da5176ca6ed268e6e8b525d49d58d22d34b5a7c2bbace1331ad71e254603e4bd57b38d4da3d20cc89dd60377123cbb1a745ea4d211a4f4bd8d58da93ae692091104b68d4d701fbac0c6034062994ac0edc81aba37543211ddecb9260cd87ad9c3c1b6dc90dbe678f4340066a46f0dee2b65d5e693bb6c2986aa795547a4baf7de0db098ecec5d0b547af835564d99f8e7eaf7dff5ddb3b01af14ee3ce43442758b623dd4cce115673aa5e63b6abf9cd67952d2d7728c4382f67dc3827d1d8faf0f2ae833161d87a6d8776ea36899 := by decide +kernel
  have hden : bracketDen (focusAt (150 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xebd6126ef25a9a4e93276aed2968594655d7ac209a0cb92b49655e318e5e29ce6ae368b88120c6f1a9d38f2ad623df75fb86de92f2b8031e3542ad6ad96b5add48d97832e59556f4d38b361724af19df5bfb4ea978a5049c3d5bb61d7ad230770369323835e724aad9be0967ec82ea24968ad79384bca8b4dc242e2e457f59e686e623a65164b2232cabdfa5a50c2465d313391a77461c23e42cd01398d08099a65af70ea6858c9974357fa931a822f43183f4604aab5ea20fe464ab6c2a15f0239bf500cbd2718c5ba2c2de8157bafec506ec1f7ff4fe281094e602f43bf009b5f9d8da5176ca6ed268e6e8b525d49d58d22d34b5a7c2bbace1331ad71e254603e4bd57b38d4da3d20cc89dd60377123cbb1a745ea4d211a4f4bd8d58da93ae692091104b68d4d701fbac0c6034062994ac0edc81aba37543211ddecb9260cd87ad9c3c1b6dc90dbe678f4340066a46f0dee2b65d5e693bb6c2986aa795547a4baf7de0db098ecec5d0b547af835564d99f8e7eaf7dff5ddb3b01af14ee3ce43442758b623dd4cce115673aa5e63b6abf9cd67952d2d7728c4382f67dc3827d1d8faf0f2ae833161d87a6d8776ea36899 : ℤ) + 5 = 0xebd6126ef25a9a4e93276aed2968594655d7ac209a0cb92b49655e318e5e29ce6ae368b88120c6f1a9d38f2ad623df75fb86de92f2b8031e3542ad6ad96b5add48d97832e59556f4d38b361724af19df5bfb4ea978a5049c3d5bb61d7ad230770369323835e724aad9be0967ec82ea24968ad79384bca8b4dc242e2e457f59e686e623a65164b2232cabdfa5a50c2465d313391a77461c23e42cd01398d08099a65af70ea6858c9974357fa931a822f43183f4604aab5ea20fe464ab6c2a15f0239bf500cbd2718c5ba2c2de8157bafec506ec1f7ff4fe281094e602f43bf009b5f9d8da5176ca6ed268e6e8b525d49d58d22d34b5a7c2bbace1331ad71e254603e4bd57b38d4da3d20cc89dd60377123cbb1a745ea4d211a4f4bd8d58da93ae692091104b68d4d701fbac0c6034062994ac0edc81aba37543211ddecb9260cd87ad9c3c1b6dc90dbe678f4340066a46f0dee2b65d5e693bb6c2986aa795547a4baf7de0db098ecec5d0b547af835564d99f8e7eaf7dff5ddb3b01af14ee3ce43442758b623dd4cce115673aa5e63b6abf9cd67952d2d7728c4382f67dc3827d1d8faf0f2ae833161d87a6d8776ea3689e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0151 :
    betaHardy (catalogLo (150 : Fin 1000)) * betaHardy (catalogHi (150 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
