import Fujii.HardyHigh.Row0139Part00
import Fujii.HardyHigh.Row0139Part01
import Fujii.HardyHigh.Row0139Part02
import Fujii.HardyHigh.Row0139Part03
import Fujii.HardyHigh.Row0139Part04
import Fujii.HardyHigh.Row0139Part05
import Fujii.HardyHigh.Row0139Part06
import Fujii.HardyHigh.Row0139Part07
import Fujii.HardyHigh.Row0139Part08
import Fujii.HardyHigh.Row0139Part09
import Fujii.HardyHigh.Row0139Part10
import Fujii.HardyHigh.Row0139Part11
import Fujii.HardyHigh.Row0139Part12
import Fujii.HardyHigh.Row0139Part13
import Fujii.HardyHigh.Row0139Part14
import Fujii.HardyHigh.Row0139Part15
import Fujii.HardyHigh.Row0139Part16
import Fujii.HardyHigh.Row0139Part17
import Fujii.HardyHigh.Row0139Part18
import Fujii.HardyHigh.Row0139Part19
import Fujii.HardyHigh.Row0139Part20
import Fujii.HardyHigh.Row0139Part21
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
  ⟨highNodesPart00, Row0139Part00.lo⟩,
  ⟨highNodesPart01, Row0139Part01.lo⟩,
  ⟨highNodesPart02, Row0139Part02.lo⟩,
  ⟨highNodesPart03, Row0139Part03.lo⟩,
  ⟨highNodesPart04, Row0139Part04.lo⟩,
  ⟨highNodesPart05, Row0139Part05.lo⟩,
  ⟨highNodesPart06, Row0139Part06.lo⟩,
  ⟨highNodesPart07, Row0139Part07.lo⟩,
  ⟨highNodesPart08, Row0139Part08.lo⟩,
  ⟨highNodesPart09, Row0139Part09.lo⟩,
  ⟨highNodesPart10, Row0139Part10.lo⟩,
  ⟨highNodesPart11, Row0139Part11.lo⟩,
  ⟨highNodesPart12, Row0139Part12.lo⟩,
  ⟨highNodesPart13, Row0139Part13.lo⟩,
  ⟨highNodesPart14, Row0139Part14.lo⟩,
  ⟨highNodesPart15, Row0139Part15.lo⟩,
  ⟨highNodesPart16, Row0139Part16.lo⟩,
  ⟨highNodesPart17, Row0139Part17.lo⟩,
  ⟨highNodesPart18, Row0139Part18.lo⟩,
  ⟨highNodesPart19, Row0139Part19.lo⟩,
  ⟨highNodesPart20, Row0139Part20.lo⟩,
  ⟨highNodesPart21, Row0139Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xdc67d6d30dbbbf079a0349d2e70c293392306f8a6724f613c5dbd13b1c936431f85413ef0fe92951af3d3b467b2a71bfdfff9bbb87a51b28b6ff8473a333e8c6d3bfdab66f2a6e52af18544a589bab69db0e9064ad60074fae634089296aa0123de93790fee1b58f1c13bd8f0bf79576d8263d1e116d40e805e701290507ffc607a821558909aef4bec49d5426988637f341430e0f4c2ea6b97193822a267e99fdafaf4567fd1c20a7d719734c32aecbbc119bbceec0b664fa222e150121d3f0a15dd2848aad9d7d5fb22cad94613aee0841d021217fb9e6f497af1bfc71c1b259fe395cf9fbdbb5f283d4cd80bf697e50e04f5aff19106a5badfd5e8e41a17d4738d878c20d4e7770e0af6337e89a2a17bb4345cc5199e91d172e7e5aeada4f1e8d6eaa8ef480358d26a3493809bc1798d27a3998ebad26e639a302860cea8f74913d83923f1de6f62e7b65c3a49e92f73665ba9bb047dc85e1d69fb48573bfd828dc7425e1c997d1f93f18fe7a6b88bdda00411a95f1e3d0539cdd37a29d69390b20895cd9e62677ebec67e3f9b8ed2c689f6d67eedad9797b14962b1a21ce3406a5b133d336a2d639543f150de8ed05 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0139Part00.lo_sum,
    Row0139Part01.lo_sum,
    Row0139Part02.lo_sum,
    Row0139Part03.lo_sum,
    Row0139Part04.lo_sum,
    Row0139Part05.lo_sum,
    Row0139Part06.lo_sum,
    Row0139Part07.lo_sum,
    Row0139Part08.lo_sum,
    Row0139Part09.lo_sum,
    Row0139Part10.lo_sum,
    Row0139Part11.lo_sum,
    Row0139Part12.lo_sum,
    Row0139Part13.lo_sum,
    Row0139Part14.lo_sum,
    Row0139Part15.lo_sum,
    Row0139Part16.lo_sum,
    Row0139Part17.lo_sum,
    Row0139Part18.lo_sum,
    Row0139Part19.lo_sum,
    Row0139Part20.lo_sum,
    Row0139Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0139Part00.hi⟩,
  ⟨highNodesPart01, Row0139Part01.hi⟩,
  ⟨highNodesPart02, Row0139Part02.hi⟩,
  ⟨highNodesPart03, Row0139Part03.hi⟩,
  ⟨highNodesPart04, Row0139Part04.hi⟩,
  ⟨highNodesPart05, Row0139Part05.hi⟩,
  ⟨highNodesPart06, Row0139Part06.hi⟩,
  ⟨highNodesPart07, Row0139Part07.hi⟩,
  ⟨highNodesPart08, Row0139Part08.hi⟩,
  ⟨highNodesPart09, Row0139Part09.hi⟩,
  ⟨highNodesPart10, Row0139Part10.hi⟩,
  ⟨highNodesPart11, Row0139Part11.hi⟩,
  ⟨highNodesPart12, Row0139Part12.hi⟩,
  ⟨highNodesPart13, Row0139Part13.hi⟩,
  ⟨highNodesPart14, Row0139Part14.hi⟩,
  ⟨highNodesPart15, Row0139Part15.hi⟩,
  ⟨highNodesPart16, Row0139Part16.hi⟩,
  ⟨highNodesPart17, Row0139Part17.hi⟩,
  ⟨highNodesPart18, Row0139Part18.hi⟩,
  ⟨highNodesPart19, Row0139Part19.hi⟩,
  ⟨highNodesPart20, Row0139Part20.hi⟩,
  ⟨highNodesPart21, Row0139Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xdc67d6d30dbbbf079a0349d2e70c293392306f8a6724f613c5dbd13b1c936431f85413ef0fe92951af3d3b467b2a71bfdfff9bbb87a51b28b6ff8473a333e8c6d3bfdab66f2a6e52af18544a589bab69db0e9064ad60074fae634089296aa0123de93790fee1b58f1c13bd8f0bf79576d8263d1e116d40e805e701290507ffc607a821558909aef4bec49d5426988637f341430e0f4c2ea6b97193822a267e99fdafaf4567fd1c20a7d719734c32aecbbc119bbceec0b664fa222e150121d3f0a15dd2848aad9d7d5fb22cad94613aee0841d021217fb9e6f497af1bfc71c1b259fe395cf9fbdbb5f283d4cd80bf697e50e04f5aff19106a5badfd5e8e41a17d4738d878c20d4e7770e0af6337e89a2a17bb4345cc5199e91d172e7e5aeada4f1e8d6eaa8ef480358d26a3493809bc1798d27a3998ebad26e639a302860cea8f74913d83923f1de6f62e7b65c3a49e92f73665ba9bb047dc85e1d69fb48573bfd828dc7425e1c997d1f93f18fe7a6b88bdda00411a95f1e3d0539cdd37a29d69390b20895cd9e62677ebec67e3f9b8ed2c689f6d67eedad9797b14962b1a21ce3406a5b133d336a2d639543f150de8ed0a (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0139Part00.hi_sum,
    Row0139Part01.hi_sum,
    Row0139Part02.hi_sum,
    Row0139Part03.hi_sum,
    Row0139Part04.hi_sum,
    Row0139Part05.hi_sum,
    Row0139Part06.hi_sum,
    Row0139Part07.hi_sum,
    Row0139Part08.hi_sum,
    Row0139Part09.hi_sum,
    Row0139Part10.hi_sum,
    Row0139Part11.hi_sum,
    Row0139Part12.hi_sum,
    Row0139Part13.hi_sum,
    Row0139Part14.hi_sum,
    Row0139Part15.hi_sum,
    Row0139Part16.hi_sum,
    Row0139Part17.hi_sum,
    Row0139Part18.hi_sum,
    Row0139Part19.hi_sum,
    Row0139Part20.hi_sum,
    Row0139Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (138 : Fin 1000) = true := by
  have hlo : (rowAt (138 : Fin 1000).val).lo = 0xdc67d6d30dbbbf079a0349d2e70c293392306f8a6724f613c5dbd13b1c936431f85413ef0fe92951af3d3b467b2a71bfdfff9bbb87a51b28b6ff8473a333e8c6d3bfdab66f2a6e52af18544a589bab69db0e9064ad60074fae634089296aa0123de93790fee1b58f1c13bd8f0bf79576d8263d1e116d40e805e701290507ffc607a821558909aef4bec49d5426988637f341430e0f4c2ea6b97193822a267e99fdafaf4567fd1c20a7d719734c32aecbbc119bbceec0b664fa222e150121d3f0a15dd2848aad9d7d5fb22cad94613aee0841d021217fb9e6f497af1bfc71c1b259fe395cf9fbdbb5f283d4cd80bf697e50e04f5aff19106a5badfd5e8e41a17d4738d878c20d4e7770e0af6337e89a2a17bb4345cc5199e91d172e7e5aeada4f1e8d6eaa8ef480358d26a3493809bc1798d27a3998ebad26e639a302860cea8f74913d83923f1de6f62e7b65c3a49e92f73665ba9bb047dc85e1d69fb48573bfd828dc7425e1c997d1f93f18fe7a6b88bdda00411a95f1e3d0539cdd37a29d69390b20895cd9e62677ebec67e3f9b8ed2c689f6d67eedad9797b14962b1a21ce3406a5b133d336a2d639543f150de8ed05 := by decide +kernel
  have hden : bracketDen (focusAt (138 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xdc67d6d30dbbbf079a0349d2e70c293392306f8a6724f613c5dbd13b1c936431f85413ef0fe92951af3d3b467b2a71bfdfff9bbb87a51b28b6ff8473a333e8c6d3bfdab66f2a6e52af18544a589bab69db0e9064ad60074fae634089296aa0123de93790fee1b58f1c13bd8f0bf79576d8263d1e116d40e805e701290507ffc607a821558909aef4bec49d5426988637f341430e0f4c2ea6b97193822a267e99fdafaf4567fd1c20a7d719734c32aecbbc119bbceec0b664fa222e150121d3f0a15dd2848aad9d7d5fb22cad94613aee0841d021217fb9e6f497af1bfc71c1b259fe395cf9fbdbb5f283d4cd80bf697e50e04f5aff19106a5badfd5e8e41a17d4738d878c20d4e7770e0af6337e89a2a17bb4345cc5199e91d172e7e5aeada4f1e8d6eaa8ef480358d26a3493809bc1798d27a3998ebad26e639a302860cea8f74913d83923f1de6f62e7b65c3a49e92f73665ba9bb047dc85e1d69fb48573bfd828dc7425e1c997d1f93f18fe7a6b88bdda00411a95f1e3d0539cdd37a29d69390b20895cd9e62677ebec67e3f9b8ed2c689f6d67eedad9797b14962b1a21ce3406a5b133d336a2d639543f150de8ed05 : ℤ) + 5 = 0xdc67d6d30dbbbf079a0349d2e70c293392306f8a6724f613c5dbd13b1c936431f85413ef0fe92951af3d3b467b2a71bfdfff9bbb87a51b28b6ff8473a333e8c6d3bfdab66f2a6e52af18544a589bab69db0e9064ad60074fae634089296aa0123de93790fee1b58f1c13bd8f0bf79576d8263d1e116d40e805e701290507ffc607a821558909aef4bec49d5426988637f341430e0f4c2ea6b97193822a267e99fdafaf4567fd1c20a7d719734c32aecbbc119bbceec0b664fa222e150121d3f0a15dd2848aad9d7d5fb22cad94613aee0841d021217fb9e6f497af1bfc71c1b259fe395cf9fbdbb5f283d4cd80bf697e50e04f5aff19106a5badfd5e8e41a17d4738d878c20d4e7770e0af6337e89a2a17bb4345cc5199e91d172e7e5aeada4f1e8d6eaa8ef480358d26a3493809bc1798d27a3998ebad26e639a302860cea8f74913d83923f1de6f62e7b65c3a49e92f73665ba9bb047dc85e1d69fb48573bfd828dc7425e1c997d1f93f18fe7a6b88bdda00411a95f1e3d0539cdd37a29d69390b20895cd9e62677ebec67e3f9b8ed2c689f6d67eedad9797b14962b1a21ce3406a5b133d336a2d639543f150de8ed0a by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0139 :
    betaHardy (catalogLo (138 : Fin 1000)) * betaHardy (catalogHi (138 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
