import Fujii.HardyHigh.Row0073Part00
import Fujii.HardyHigh.Row0073Part01
import Fujii.HardyHigh.Row0073Part02
import Fujii.HardyHigh.Row0073Part03
import Fujii.HardyHigh.Row0073Part04
import Fujii.HardyHigh.Row0073Part05
import Fujii.HardyHigh.Row0073Part06
import Fujii.HardyHigh.Row0073Part07
import Fujii.HardyHigh.Row0073Part08
import Fujii.HardyHigh.Row0073Part09
import Fujii.HardyHigh.Row0073Part10
import Fujii.HardyHigh.Row0073Part11
import Fujii.HardyHigh.Row0073Part12
import Fujii.HardyHigh.Row0073Part13
import Fujii.HardyHigh.Row0073Part14
import Fujii.HardyHigh.Row0073Part15
import Fujii.HardyHigh.Row0073Part16
import Fujii.HardyHigh.Row0073Part17
import Fujii.HardyHigh.Row0073Part18
import Fujii.HardyHigh.Row0073Part19
import Fujii.HardyHigh.Row0073Part20
import Fujii.HardyHigh.Row0073Part21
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
  ⟨highNodesPart00, Row0073Part00.lo⟩,
  ⟨highNodesPart01, Row0073Part01.lo⟩,
  ⟨highNodesPart02, Row0073Part02.lo⟩,
  ⟨highNodesPart03, Row0073Part03.lo⟩,
  ⟨highNodesPart04, Row0073Part04.lo⟩,
  ⟨highNodesPart05, Row0073Part05.lo⟩,
  ⟨highNodesPart06, Row0073Part06.lo⟩,
  ⟨highNodesPart07, Row0073Part07.lo⟩,
  ⟨highNodesPart08, Row0073Part08.lo⟩,
  ⟨highNodesPart09, Row0073Part09.lo⟩,
  ⟨highNodesPart10, Row0073Part10.lo⟩,
  ⟨highNodesPart11, Row0073Part11.lo⟩,
  ⟨highNodesPart12, Row0073Part12.lo⟩,
  ⟨highNodesPart13, Row0073Part13.lo⟩,
  ⟨highNodesPart14, Row0073Part14.lo⟩,
  ⟨highNodesPart15, Row0073Part15.lo⟩,
  ⟨highNodesPart16, Row0073Part16.lo⟩,
  ⟨highNodesPart17, Row0073Part17.lo⟩,
  ⟨highNodesPart18, Row0073Part18.lo⟩,
  ⟨highNodesPart19, Row0073Part19.lo⟩,
  ⟨highNodesPart20, Row0073Part20.lo⟩,
  ⟨highNodesPart21, Row0073Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x8424c16fa5b6ac007d085891316de7abc2d458313a384e8aaa0a1bdee0b969b77f0329901c006e438483df70a09a90538855a1770bf2b92ed18722c4f22b4edb8cfaa2a49fe919d1c2152094ed95d462bd9965f7008abb955cb01cd3743acf9f78dba7b679a65feb8bc76073f4add6bb1b42f6d08e6ba9e149fa2094bd4ea95ab6d160d56cb29144d2fe226a6cb7ae6ab4dd142d31b6150b1f573d65eedbb394040ac15211905a217318212ffac3605c72c858c562458acc8857ce85b2481b5bd188c8b85df271a0cc5ceb8778e941c2147ae69a757d0846475bcbbfb93e23eb5af9e5025b73c26402d9810212f85c9d407ebb887580cd5d6aa713d45c9f9181ff51f1568e07b2b3c44fea7610d9d2aa9b27b428023037aee89575fa6872f729df115d3774f52f571af50e7290b426b718b008de67783e4331cd24bf43e883c80cdd9b2873b8d42e2f1a7f7ecfb584a19db0ae7879f03169e3856c8dd4fd2e03029a06aef3abbe8da3e03d6acf09cb1149a8ef6b59b22ca726dfa503c7572aa871bfec15b46a7bef73ffecdb489b0746c1acd03c10bd35fc6adbf4d72b79c960c88efe10d9009158e2f383fff24eda668d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0073Part00.lo_sum,
    Row0073Part01.lo_sum,
    Row0073Part02.lo_sum,
    Row0073Part03.lo_sum,
    Row0073Part04.lo_sum,
    Row0073Part05.lo_sum,
    Row0073Part06.lo_sum,
    Row0073Part07.lo_sum,
    Row0073Part08.lo_sum,
    Row0073Part09.lo_sum,
    Row0073Part10.lo_sum,
    Row0073Part11.lo_sum,
    Row0073Part12.lo_sum,
    Row0073Part13.lo_sum,
    Row0073Part14.lo_sum,
    Row0073Part15.lo_sum,
    Row0073Part16.lo_sum,
    Row0073Part17.lo_sum,
    Row0073Part18.lo_sum,
    Row0073Part19.lo_sum,
    Row0073Part20.lo_sum,
    Row0073Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0073Part00.hi⟩,
  ⟨highNodesPart01, Row0073Part01.hi⟩,
  ⟨highNodesPart02, Row0073Part02.hi⟩,
  ⟨highNodesPart03, Row0073Part03.hi⟩,
  ⟨highNodesPart04, Row0073Part04.hi⟩,
  ⟨highNodesPart05, Row0073Part05.hi⟩,
  ⟨highNodesPart06, Row0073Part06.hi⟩,
  ⟨highNodesPart07, Row0073Part07.hi⟩,
  ⟨highNodesPart08, Row0073Part08.hi⟩,
  ⟨highNodesPart09, Row0073Part09.hi⟩,
  ⟨highNodesPart10, Row0073Part10.hi⟩,
  ⟨highNodesPart11, Row0073Part11.hi⟩,
  ⟨highNodesPart12, Row0073Part12.hi⟩,
  ⟨highNodesPart13, Row0073Part13.hi⟩,
  ⟨highNodesPart14, Row0073Part14.hi⟩,
  ⟨highNodesPart15, Row0073Part15.hi⟩,
  ⟨highNodesPart16, Row0073Part16.hi⟩,
  ⟨highNodesPart17, Row0073Part17.hi⟩,
  ⟨highNodesPart18, Row0073Part18.hi⟩,
  ⟨highNodesPart19, Row0073Part19.hi⟩,
  ⟨highNodesPart20, Row0073Part20.hi⟩,
  ⟨highNodesPart21, Row0073Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x8424c16fa5b6ac007d085891316de7abc2d458313a384e8aaa0a1bdee0b969b77f0329901c006e438483df70a09a90538855a1770bf2b92ed18722c4f22b4edb8cfaa2a49fe919d1c2152094ed95d462bd9965f7008abb955cb01cd3743acf9f78dba7b679a65feb8bc76073f4add6bb1b42f6d08e6ba9e149fa2094bd4ea95ab6d160d56cb29144d2fe226a6cb7ae6ab4dd142d31b6150b1f573d65eedbb394040ac15211905a217318212ffac3605c72c858c562458acc8857ce85b2481b5bd188c8b85df271a0cc5ceb8778e941c2147ae69a757d0846475bcbbfb93e23eb5af9e5025b73c26402d9810212f85c9d407ebb887580cd5d6aa713d45c9f9181ff51f1568e07b2b3c44fea7610d9d2aa9b27b428023037aee89575fa6872f729df115d3774f52f571af50e7290b426b718b008de67783e4331cd24bf43e883c80cdd9b2873b8d42e2f1a7f7ecfb584a19db0ae7879f03169e3856c8dd4fd2e03029a06aef3abbe8da3e03d6acf09cb1149a8ef6b59b22ca726dfa503c7572aa871bfec15b46a7bef73ffecdb489b0746c1acd03c10bd35fc6adbf4d72b79c960c88efe10d9009158e2f383fff24eda6692 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0073Part00.hi_sum,
    Row0073Part01.hi_sum,
    Row0073Part02.hi_sum,
    Row0073Part03.hi_sum,
    Row0073Part04.hi_sum,
    Row0073Part05.hi_sum,
    Row0073Part06.hi_sum,
    Row0073Part07.hi_sum,
    Row0073Part08.hi_sum,
    Row0073Part09.hi_sum,
    Row0073Part10.hi_sum,
    Row0073Part11.hi_sum,
    Row0073Part12.hi_sum,
    Row0073Part13.hi_sum,
    Row0073Part14.hi_sum,
    Row0073Part15.hi_sum,
    Row0073Part16.hi_sum,
    Row0073Part17.hi_sum,
    Row0073Part18.hi_sum,
    Row0073Part19.hi_sum,
    Row0073Part20.hi_sum,
    Row0073Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (72 : Fin 1000) = true := by
  have hlo : (rowAt (72 : Fin 1000).val).lo = 0x8424c16fa5b6ac007d085891316de7abc2d458313a384e8aaa0a1bdee0b969b77f0329901c006e438483df70a09a90538855a1770bf2b92ed18722c4f22b4edb8cfaa2a49fe919d1c2152094ed95d462bd9965f7008abb955cb01cd3743acf9f78dba7b679a65feb8bc76073f4add6bb1b42f6d08e6ba9e149fa2094bd4ea95ab6d160d56cb29144d2fe226a6cb7ae6ab4dd142d31b6150b1f573d65eedbb394040ac15211905a217318212ffac3605c72c858c562458acc8857ce85b2481b5bd188c8b85df271a0cc5ceb8778e941c2147ae69a757d0846475bcbbfb93e23eb5af9e5025b73c26402d9810212f85c9d407ebb887580cd5d6aa713d45c9f9181ff51f1568e07b2b3c44fea7610d9d2aa9b27b428023037aee89575fa6872f729df115d3774f52f571af50e7290b426b718b008de67783e4331cd24bf43e883c80cdd9b2873b8d42e2f1a7f7ecfb584a19db0ae7879f03169e3856c8dd4fd2e03029a06aef3abbe8da3e03d6acf09cb1149a8ef6b59b22ca726dfa503c7572aa871bfec15b46a7bef73ffecdb489b0746c1acd03c10bd35fc6adbf4d72b79c960c88efe10d9009158e2f383fff24eda668d := by decide +kernel
  have hden : bracketDen (focusAt (72 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x8424c16fa5b6ac007d085891316de7abc2d458313a384e8aaa0a1bdee0b969b77f0329901c006e438483df70a09a90538855a1770bf2b92ed18722c4f22b4edb8cfaa2a49fe919d1c2152094ed95d462bd9965f7008abb955cb01cd3743acf9f78dba7b679a65feb8bc76073f4add6bb1b42f6d08e6ba9e149fa2094bd4ea95ab6d160d56cb29144d2fe226a6cb7ae6ab4dd142d31b6150b1f573d65eedbb394040ac15211905a217318212ffac3605c72c858c562458acc8857ce85b2481b5bd188c8b85df271a0cc5ceb8778e941c2147ae69a757d0846475bcbbfb93e23eb5af9e5025b73c26402d9810212f85c9d407ebb887580cd5d6aa713d45c9f9181ff51f1568e07b2b3c44fea7610d9d2aa9b27b428023037aee89575fa6872f729df115d3774f52f571af50e7290b426b718b008de67783e4331cd24bf43e883c80cdd9b2873b8d42e2f1a7f7ecfb584a19db0ae7879f03169e3856c8dd4fd2e03029a06aef3abbe8da3e03d6acf09cb1149a8ef6b59b22ca726dfa503c7572aa871bfec15b46a7bef73ffecdb489b0746c1acd03c10bd35fc6adbf4d72b79c960c88efe10d9009158e2f383fff24eda668d : ℤ) + 5 = 0x8424c16fa5b6ac007d085891316de7abc2d458313a384e8aaa0a1bdee0b969b77f0329901c006e438483df70a09a90538855a1770bf2b92ed18722c4f22b4edb8cfaa2a49fe919d1c2152094ed95d462bd9965f7008abb955cb01cd3743acf9f78dba7b679a65feb8bc76073f4add6bb1b42f6d08e6ba9e149fa2094bd4ea95ab6d160d56cb29144d2fe226a6cb7ae6ab4dd142d31b6150b1f573d65eedbb394040ac15211905a217318212ffac3605c72c858c562458acc8857ce85b2481b5bd188c8b85df271a0cc5ceb8778e941c2147ae69a757d0846475bcbbfb93e23eb5af9e5025b73c26402d9810212f85c9d407ebb887580cd5d6aa713d45c9f9181ff51f1568e07b2b3c44fea7610d9d2aa9b27b428023037aee89575fa6872f729df115d3774f52f571af50e7290b426b718b008de67783e4331cd24bf43e883c80cdd9b2873b8d42e2f1a7f7ecfb584a19db0ae7879f03169e3856c8dd4fd2e03029a06aef3abbe8da3e03d6acf09cb1149a8ef6b59b22ca726dfa503c7572aa871bfec15b46a7bef73ffecdb489b0746c1acd03c10bd35fc6adbf4d72b79c960c88efe10d9009158e2f383fff24eda6692 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0073 :
    betaHardy (catalogLo (72 : Fin 1000)) * betaHardy (catalogHi (72 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
