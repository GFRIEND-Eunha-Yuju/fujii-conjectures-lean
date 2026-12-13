import Fujii.HardyHigh.Row0088Part00
import Fujii.HardyHigh.Row0088Part01
import Fujii.HardyHigh.Row0088Part02
import Fujii.HardyHigh.Row0088Part03
import Fujii.HardyHigh.Row0088Part04
import Fujii.HardyHigh.Row0088Part05
import Fujii.HardyHigh.Row0088Part06
import Fujii.HardyHigh.Row0088Part07
import Fujii.HardyHigh.Row0088Part08
import Fujii.HardyHigh.Row0088Part09
import Fujii.HardyHigh.Row0088Part10
import Fujii.HardyHigh.Row0088Part11
import Fujii.HardyHigh.Row0088Part12
import Fujii.HardyHigh.Row0088Part13
import Fujii.HardyHigh.Row0088Part14
import Fujii.HardyHigh.Row0088Part15
import Fujii.HardyHigh.Row0088Part16
import Fujii.HardyHigh.Row0088Part17
import Fujii.HardyHigh.Row0088Part18
import Fujii.HardyHigh.Row0088Part19
import Fujii.HardyHigh.Row0088Part20
import Fujii.HardyHigh.Row0088Part21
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
  ⟨highNodesPart00, Row0088Part00.lo⟩,
  ⟨highNodesPart01, Row0088Part01.lo⟩,
  ⟨highNodesPart02, Row0088Part02.lo⟩,
  ⟨highNodesPart03, Row0088Part03.lo⟩,
  ⟨highNodesPart04, Row0088Part04.lo⟩,
  ⟨highNodesPart05, Row0088Part05.lo⟩,
  ⟨highNodesPart06, Row0088Part06.lo⟩,
  ⟨highNodesPart07, Row0088Part07.lo⟩,
  ⟨highNodesPart08, Row0088Part08.lo⟩,
  ⟨highNodesPart09, Row0088Part09.lo⟩,
  ⟨highNodesPart10, Row0088Part10.lo⟩,
  ⟨highNodesPart11, Row0088Part11.lo⟩,
  ⟨highNodesPart12, Row0088Part12.lo⟩,
  ⟨highNodesPart13, Row0088Part13.lo⟩,
  ⟨highNodesPart14, Row0088Part14.lo⟩,
  ⟨highNodesPart15, Row0088Part15.lo⟩,
  ⟨highNodesPart16, Row0088Part16.lo⟩,
  ⟨highNodesPart17, Row0088Part17.lo⟩,
  ⟨highNodesPart18, Row0088Part18.lo⟩,
  ⟨highNodesPart19, Row0088Part19.lo⟩,
  ⟨highNodesPart20, Row0088Part20.lo⟩,
  ⟨highNodesPart21, Row0088Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x99b319d019dde6e68f8478c4492fa4642628025db486565e48db6072189280162077b90d61d1a268d79f07eacbfba55043681180de7f0e3d8446eea85847db72891f984bc7a7263b10c7a574e7dea4d7dcbc06a82ced6f56baa9cd55ba75180266c151d06472c99ff0aea3669c75944da4aa5a4315106c9bd908d287ef7e7474e20e41ab8e5b69ccea1e7ff98699642fad4a6f64ad71a8ce2c2c6734eb936d0dfe58d499277f51fe3e2b62de6a48f71e821eed0b81d287f762fc5d1c2e35b4d16ca825d28366cc118ad5c55cfea4475d764ba9e536f6fbdb2bf19dd946b7e4b888b6a08c4dd3d1d2599c30f6b880e69bb5c29578d08df144536ac19f1e52e86b1ae153f8de6ee8f3e89932054f7d12be41adbd44541ef3df91482eb264927afc1c30303b9e313234902e95faba91498d462800127b85606ca3c1b34c453711641fab0cec71f00efd4badd03b92667095037b7567a3920c522b01125471490c7ce02e04e8ee706f2fcdf089c61d9c0fb77e1815dd8cd33924f7c89f082c500123705d22b11aa474e7ab69146a2e1912863d08020ae6a550adae58a0bb7003a2dec45f8f8ffc862cf1bda0bdb21faa2584f1 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0088Part00.lo_sum,
    Row0088Part01.lo_sum,
    Row0088Part02.lo_sum,
    Row0088Part03.lo_sum,
    Row0088Part04.lo_sum,
    Row0088Part05.lo_sum,
    Row0088Part06.lo_sum,
    Row0088Part07.lo_sum,
    Row0088Part08.lo_sum,
    Row0088Part09.lo_sum,
    Row0088Part10.lo_sum,
    Row0088Part11.lo_sum,
    Row0088Part12.lo_sum,
    Row0088Part13.lo_sum,
    Row0088Part14.lo_sum,
    Row0088Part15.lo_sum,
    Row0088Part16.lo_sum,
    Row0088Part17.lo_sum,
    Row0088Part18.lo_sum,
    Row0088Part19.lo_sum,
    Row0088Part20.lo_sum,
    Row0088Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0088Part00.hi⟩,
  ⟨highNodesPart01, Row0088Part01.hi⟩,
  ⟨highNodesPart02, Row0088Part02.hi⟩,
  ⟨highNodesPart03, Row0088Part03.hi⟩,
  ⟨highNodesPart04, Row0088Part04.hi⟩,
  ⟨highNodesPart05, Row0088Part05.hi⟩,
  ⟨highNodesPart06, Row0088Part06.hi⟩,
  ⟨highNodesPart07, Row0088Part07.hi⟩,
  ⟨highNodesPart08, Row0088Part08.hi⟩,
  ⟨highNodesPart09, Row0088Part09.hi⟩,
  ⟨highNodesPart10, Row0088Part10.hi⟩,
  ⟨highNodesPart11, Row0088Part11.hi⟩,
  ⟨highNodesPart12, Row0088Part12.hi⟩,
  ⟨highNodesPart13, Row0088Part13.hi⟩,
  ⟨highNodesPart14, Row0088Part14.hi⟩,
  ⟨highNodesPart15, Row0088Part15.hi⟩,
  ⟨highNodesPart16, Row0088Part16.hi⟩,
  ⟨highNodesPart17, Row0088Part17.hi⟩,
  ⟨highNodesPart18, Row0088Part18.hi⟩,
  ⟨highNodesPart19, Row0088Part19.hi⟩,
  ⟨highNodesPart20, Row0088Part20.hi⟩,
  ⟨highNodesPart21, Row0088Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x99b319d019dde6e68f8478c4492fa4642628025db486565e48db6072189280162077b90d61d1a268d79f07eacbfba55043681180de7f0e3d8446eea85847db72891f984bc7a7263b10c7a574e7dea4d7dcbc06a82ced6f56baa9cd55ba75180266c151d06472c99ff0aea3669c75944da4aa5a4315106c9bd908d287ef7e7474e20e41ab8e5b69ccea1e7ff98699642fad4a6f64ad71a8ce2c2c6734eb936d0dfe58d499277f51fe3e2b62de6a48f71e821eed0b81d287f762fc5d1c2e35b4d16ca825d28366cc118ad5c55cfea4475d764ba9e536f6fbdb2bf19dd946b7e4b888b6a08c4dd3d1d2599c30f6b880e69bb5c29578d08df144536ac19f1e52e86b1ae153f8de6ee8f3e89932054f7d12be41adbd44541ef3df91482eb264927afc1c30303b9e313234902e95faba91498d462800127b85606ca3c1b34c453711641fab0cec71f00efd4badd03b92667095037b7567a3920c522b01125471490c7ce02e04e8ee706f2fcdf089c61d9c0fb77e1815dd8cd33924f7c89f082c500123705d22b11aa474e7ab69146a2e1912863d08020ae6a550adae58a0bb7003a2dec45f8f8ffc862cf1bda0bdb21faa2584f6 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0088Part00.hi_sum,
    Row0088Part01.hi_sum,
    Row0088Part02.hi_sum,
    Row0088Part03.hi_sum,
    Row0088Part04.hi_sum,
    Row0088Part05.hi_sum,
    Row0088Part06.hi_sum,
    Row0088Part07.hi_sum,
    Row0088Part08.hi_sum,
    Row0088Part09.hi_sum,
    Row0088Part10.hi_sum,
    Row0088Part11.hi_sum,
    Row0088Part12.hi_sum,
    Row0088Part13.hi_sum,
    Row0088Part14.hi_sum,
    Row0088Part15.hi_sum,
    Row0088Part16.hi_sum,
    Row0088Part17.hi_sum,
    Row0088Part18.hi_sum,
    Row0088Part19.hi_sum,
    Row0088Part20.hi_sum,
    Row0088Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (87 : Fin 1000) = true := by
  have hlo : (rowAt (87 : Fin 1000).val).lo = 0x99b319d019dde6e68f8478c4492fa4642628025db486565e48db6072189280162077b90d61d1a268d79f07eacbfba55043681180de7f0e3d8446eea85847db72891f984bc7a7263b10c7a574e7dea4d7dcbc06a82ced6f56baa9cd55ba75180266c151d06472c99ff0aea3669c75944da4aa5a4315106c9bd908d287ef7e7474e20e41ab8e5b69ccea1e7ff98699642fad4a6f64ad71a8ce2c2c6734eb936d0dfe58d499277f51fe3e2b62de6a48f71e821eed0b81d287f762fc5d1c2e35b4d16ca825d28366cc118ad5c55cfea4475d764ba9e536f6fbdb2bf19dd946b7e4b888b6a08c4dd3d1d2599c30f6b880e69bb5c29578d08df144536ac19f1e52e86b1ae153f8de6ee8f3e89932054f7d12be41adbd44541ef3df91482eb264927afc1c30303b9e313234902e95faba91498d462800127b85606ca3c1b34c453711641fab0cec71f00efd4badd03b92667095037b7567a3920c522b01125471490c7ce02e04e8ee706f2fcdf089c61d9c0fb77e1815dd8cd33924f7c89f082c500123705d22b11aa474e7ab69146a2e1912863d08020ae6a550adae58a0bb7003a2dec45f8f8ffc862cf1bda0bdb21faa2584f1 := by decide +kernel
  have hden : bracketDen (focusAt (87 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x99b319d019dde6e68f8478c4492fa4642628025db486565e48db6072189280162077b90d61d1a268d79f07eacbfba55043681180de7f0e3d8446eea85847db72891f984bc7a7263b10c7a574e7dea4d7dcbc06a82ced6f56baa9cd55ba75180266c151d06472c99ff0aea3669c75944da4aa5a4315106c9bd908d287ef7e7474e20e41ab8e5b69ccea1e7ff98699642fad4a6f64ad71a8ce2c2c6734eb936d0dfe58d499277f51fe3e2b62de6a48f71e821eed0b81d287f762fc5d1c2e35b4d16ca825d28366cc118ad5c55cfea4475d764ba9e536f6fbdb2bf19dd946b7e4b888b6a08c4dd3d1d2599c30f6b880e69bb5c29578d08df144536ac19f1e52e86b1ae153f8de6ee8f3e89932054f7d12be41adbd44541ef3df91482eb264927afc1c30303b9e313234902e95faba91498d462800127b85606ca3c1b34c453711641fab0cec71f00efd4badd03b92667095037b7567a3920c522b01125471490c7ce02e04e8ee706f2fcdf089c61d9c0fb77e1815dd8cd33924f7c89f082c500123705d22b11aa474e7ab69146a2e1912863d08020ae6a550adae58a0bb7003a2dec45f8f8ffc862cf1bda0bdb21faa2584f1 : ℤ) + 5 = 0x99b319d019dde6e68f8478c4492fa4642628025db486565e48db6072189280162077b90d61d1a268d79f07eacbfba55043681180de7f0e3d8446eea85847db72891f984bc7a7263b10c7a574e7dea4d7dcbc06a82ced6f56baa9cd55ba75180266c151d06472c99ff0aea3669c75944da4aa5a4315106c9bd908d287ef7e7474e20e41ab8e5b69ccea1e7ff98699642fad4a6f64ad71a8ce2c2c6734eb936d0dfe58d499277f51fe3e2b62de6a48f71e821eed0b81d287f762fc5d1c2e35b4d16ca825d28366cc118ad5c55cfea4475d764ba9e536f6fbdb2bf19dd946b7e4b888b6a08c4dd3d1d2599c30f6b880e69bb5c29578d08df144536ac19f1e52e86b1ae153f8de6ee8f3e89932054f7d12be41adbd44541ef3df91482eb264927afc1c30303b9e313234902e95faba91498d462800127b85606ca3c1b34c453711641fab0cec71f00efd4badd03b92667095037b7567a3920c522b01125471490c7ce02e04e8ee706f2fcdf089c61d9c0fb77e1815dd8cd33924f7c89f082c500123705d22b11aa474e7ab69146a2e1912863d08020ae6a550adae58a0bb7003a2dec45f8f8ffc862cf1bda0bdb21faa2584f6 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0088 :
    betaHardy (catalogLo (87 : Fin 1000)) * betaHardy (catalogHi (87 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
