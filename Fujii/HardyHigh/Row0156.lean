import Fujii.HardyHigh.Row0156Part00
import Fujii.HardyHigh.Row0156Part01
import Fujii.HardyHigh.Row0156Part02
import Fujii.HardyHigh.Row0156Part03
import Fujii.HardyHigh.Row0156Part04
import Fujii.HardyHigh.Row0156Part05
import Fujii.HardyHigh.Row0156Part06
import Fujii.HardyHigh.Row0156Part07
import Fujii.HardyHigh.Row0156Part08
import Fujii.HardyHigh.Row0156Part09
import Fujii.HardyHigh.Row0156Part10
import Fujii.HardyHigh.Row0156Part11
import Fujii.HardyHigh.Row0156Part12
import Fujii.HardyHigh.Row0156Part13
import Fujii.HardyHigh.Row0156Part14
import Fujii.HardyHigh.Row0156Part15
import Fujii.HardyHigh.Row0156Part16
import Fujii.HardyHigh.Row0156Part17
import Fujii.HardyHigh.Row0156Part18
import Fujii.HardyHigh.Row0156Part19
import Fujii.HardyHigh.Row0156Part20
import Fujii.HardyHigh.Row0156Part21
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
  ⟨highNodesPart00, Row0156Part00.lo⟩,
  ⟨highNodesPart01, Row0156Part01.lo⟩,
  ⟨highNodesPart02, Row0156Part02.lo⟩,
  ⟨highNodesPart03, Row0156Part03.lo⟩,
  ⟨highNodesPart04, Row0156Part04.lo⟩,
  ⟨highNodesPart05, Row0156Part05.lo⟩,
  ⟨highNodesPart06, Row0156Part06.lo⟩,
  ⟨highNodesPart07, Row0156Part07.lo⟩,
  ⟨highNodesPart08, Row0156Part08.lo⟩,
  ⟨highNodesPart09, Row0156Part09.lo⟩,
  ⟨highNodesPart10, Row0156Part10.lo⟩,
  ⟨highNodesPart11, Row0156Part11.lo⟩,
  ⟨highNodesPart12, Row0156Part12.lo⟩,
  ⟨highNodesPart13, Row0156Part13.lo⟩,
  ⟨highNodesPart14, Row0156Part14.lo⟩,
  ⟨highNodesPart15, Row0156Part15.lo⟩,
  ⟨highNodesPart16, Row0156Part16.lo⟩,
  ⟨highNodesPart17, Row0156Part17.lo⟩,
  ⟨highNodesPart18, Row0156Part18.lo⟩,
  ⟨highNodesPart19, Row0156Part19.lo⟩,
  ⟨highNodesPart20, Row0156Part20.lo⟩,
  ⟨highNodesPart21, Row0156Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf17a5906a4bdb57401e0821d0617dbe2b8bf342d2379ceb13fc3b718cdd136aa54303f636cb0f9073d318459fb7b8ebe1a8d10dba95ec6d9f5423a0384eae904211b0f367b058ca3728e0a1bb0a48d1e69014602426d9df78a7f493e811366a867228cab26eaf13905ee401078a846a0d4c57fbf4b743830c1f10e742b0b85f13f187adc6309fd3eff33a1b16dedb7feefb9c6b6c8f2f93af889417fea15689a6452a52f04e3ebdc2f3db4f555efefe51bd50bdba1ab56405ee607109a11796726d25c68281f9100ff4c1d803e94f894b83d966379da4deb76f059a824af60705d42a8e9ad47c819f025159ee06bdd20fb6cadb958cdf91e9487d8715909ccd4714d874d5ce1ed42b26af4986e92c9488181e263d5ab1c5d9fc5f6b8ad06fa27a819cd3bc8bd16b53ae4fc07272f26003208f7254f5168e5b8edd1916feaf5cb222f42fd2744657dcb96024e161141bb928c14413de5b999017db4ae6f1edd2d2e26011fe84f81576263851cff7bf1308cf8487485b7dc6edee670eabba6440c36f1ee3f65947d669fc2fb381713fc26f000dc71d11abcb341ee0bf242dbbc346a07859f118de678820e0730cffd69708e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0156Part00.lo_sum,
    Row0156Part01.lo_sum,
    Row0156Part02.lo_sum,
    Row0156Part03.lo_sum,
    Row0156Part04.lo_sum,
    Row0156Part05.lo_sum,
    Row0156Part06.lo_sum,
    Row0156Part07.lo_sum,
    Row0156Part08.lo_sum,
    Row0156Part09.lo_sum,
    Row0156Part10.lo_sum,
    Row0156Part11.lo_sum,
    Row0156Part12.lo_sum,
    Row0156Part13.lo_sum,
    Row0156Part14.lo_sum,
    Row0156Part15.lo_sum,
    Row0156Part16.lo_sum,
    Row0156Part17.lo_sum,
    Row0156Part18.lo_sum,
    Row0156Part19.lo_sum,
    Row0156Part20.lo_sum,
    Row0156Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0156Part00.hi⟩,
  ⟨highNodesPart01, Row0156Part01.hi⟩,
  ⟨highNodesPart02, Row0156Part02.hi⟩,
  ⟨highNodesPart03, Row0156Part03.hi⟩,
  ⟨highNodesPart04, Row0156Part04.hi⟩,
  ⟨highNodesPart05, Row0156Part05.hi⟩,
  ⟨highNodesPart06, Row0156Part06.hi⟩,
  ⟨highNodesPart07, Row0156Part07.hi⟩,
  ⟨highNodesPart08, Row0156Part08.hi⟩,
  ⟨highNodesPart09, Row0156Part09.hi⟩,
  ⟨highNodesPart10, Row0156Part10.hi⟩,
  ⟨highNodesPart11, Row0156Part11.hi⟩,
  ⟨highNodesPart12, Row0156Part12.hi⟩,
  ⟨highNodesPart13, Row0156Part13.hi⟩,
  ⟨highNodesPart14, Row0156Part14.hi⟩,
  ⟨highNodesPart15, Row0156Part15.hi⟩,
  ⟨highNodesPart16, Row0156Part16.hi⟩,
  ⟨highNodesPart17, Row0156Part17.hi⟩,
  ⟨highNodesPart18, Row0156Part18.hi⟩,
  ⟨highNodesPart19, Row0156Part19.hi⟩,
  ⟨highNodesPart20, Row0156Part20.hi⟩,
  ⟨highNodesPart21, Row0156Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf17a5906a4bdb57401e0821d0617dbe2b8bf342d2379ceb13fc3b718cdd136aa54303f636cb0f9073d318459fb7b8ebe1a8d10dba95ec6d9f5423a0384eae904211b0f367b058ca3728e0a1bb0a48d1e69014602426d9df78a7f493e811366a867228cab26eaf13905ee401078a846a0d4c57fbf4b743830c1f10e742b0b85f13f187adc6309fd3eff33a1b16dedb7feefb9c6b6c8f2f93af889417fea15689a6452a52f04e3ebdc2f3db4f555efefe51bd50bdba1ab56405ee607109a11796726d25c68281f9100ff4c1d803e94f894b83d966379da4deb76f059a824af60705d42a8e9ad47c819f025159ee06bdd20fb6cadb958cdf91e9487d8715909ccd4714d874d5ce1ed42b26af4986e92c9488181e263d5ab1c5d9fc5f6b8ad06fa27a819cd3bc8bd16b53ae4fc07272f26003208f7254f5168e5b8edd1916feaf5cb222f42fd2744657dcb96024e161141bb928c14413de5b999017db4ae6f1edd2d2e26011fe84f81576263851cff7bf1308cf8487485b7dc6edee670eabba6440c36f1ee3f65947d669fc2fb381713fc26f000dc71d11abcb341ee0bf242dbbc346a07859f118de678820e0730cffd697093 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0156Part00.hi_sum,
    Row0156Part01.hi_sum,
    Row0156Part02.hi_sum,
    Row0156Part03.hi_sum,
    Row0156Part04.hi_sum,
    Row0156Part05.hi_sum,
    Row0156Part06.hi_sum,
    Row0156Part07.hi_sum,
    Row0156Part08.hi_sum,
    Row0156Part09.hi_sum,
    Row0156Part10.hi_sum,
    Row0156Part11.hi_sum,
    Row0156Part12.hi_sum,
    Row0156Part13.hi_sum,
    Row0156Part14.hi_sum,
    Row0156Part15.hi_sum,
    Row0156Part16.hi_sum,
    Row0156Part17.hi_sum,
    Row0156Part18.hi_sum,
    Row0156Part19.hi_sum,
    Row0156Part20.hi_sum,
    Row0156Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (155 : Fin 1000) = true := by
  have hlo : (rowAt (155 : Fin 1000).val).lo = 0xf17a5906a4bdb57401e0821d0617dbe2b8bf342d2379ceb13fc3b718cdd136aa54303f636cb0f9073d318459fb7b8ebe1a8d10dba95ec6d9f5423a0384eae904211b0f367b058ca3728e0a1bb0a48d1e69014602426d9df78a7f493e811366a867228cab26eaf13905ee401078a846a0d4c57fbf4b743830c1f10e742b0b85f13f187adc6309fd3eff33a1b16dedb7feefb9c6b6c8f2f93af889417fea15689a6452a52f04e3ebdc2f3db4f555efefe51bd50bdba1ab56405ee607109a11796726d25c68281f9100ff4c1d803e94f894b83d966379da4deb76f059a824af60705d42a8e9ad47c819f025159ee06bdd20fb6cadb958cdf91e9487d8715909ccd4714d874d5ce1ed42b26af4986e92c9488181e263d5ab1c5d9fc5f6b8ad06fa27a819cd3bc8bd16b53ae4fc07272f26003208f7254f5168e5b8edd1916feaf5cb222f42fd2744657dcb96024e161141bb928c14413de5b999017db4ae6f1edd2d2e26011fe84f81576263851cff7bf1308cf8487485b7dc6edee670eabba6440c36f1ee3f65947d669fc2fb381713fc26f000dc71d11abcb341ee0bf242dbbc346a07859f118de678820e0730cffd69708e := by decide +kernel
  have hden : bracketDen (focusAt (155 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf17a5906a4bdb57401e0821d0617dbe2b8bf342d2379ceb13fc3b718cdd136aa54303f636cb0f9073d318459fb7b8ebe1a8d10dba95ec6d9f5423a0384eae904211b0f367b058ca3728e0a1bb0a48d1e69014602426d9df78a7f493e811366a867228cab26eaf13905ee401078a846a0d4c57fbf4b743830c1f10e742b0b85f13f187adc6309fd3eff33a1b16dedb7feefb9c6b6c8f2f93af889417fea15689a6452a52f04e3ebdc2f3db4f555efefe51bd50bdba1ab56405ee607109a11796726d25c68281f9100ff4c1d803e94f894b83d966379da4deb76f059a824af60705d42a8e9ad47c819f025159ee06bdd20fb6cadb958cdf91e9487d8715909ccd4714d874d5ce1ed42b26af4986e92c9488181e263d5ab1c5d9fc5f6b8ad06fa27a819cd3bc8bd16b53ae4fc07272f26003208f7254f5168e5b8edd1916feaf5cb222f42fd2744657dcb96024e161141bb928c14413de5b999017db4ae6f1edd2d2e26011fe84f81576263851cff7bf1308cf8487485b7dc6edee670eabba6440c36f1ee3f65947d669fc2fb381713fc26f000dc71d11abcb341ee0bf242dbbc346a07859f118de678820e0730cffd69708e : ℤ) + 5 = 0xf17a5906a4bdb57401e0821d0617dbe2b8bf342d2379ceb13fc3b718cdd136aa54303f636cb0f9073d318459fb7b8ebe1a8d10dba95ec6d9f5423a0384eae904211b0f367b058ca3728e0a1bb0a48d1e69014602426d9df78a7f493e811366a867228cab26eaf13905ee401078a846a0d4c57fbf4b743830c1f10e742b0b85f13f187adc6309fd3eff33a1b16dedb7feefb9c6b6c8f2f93af889417fea15689a6452a52f04e3ebdc2f3db4f555efefe51bd50bdba1ab56405ee607109a11796726d25c68281f9100ff4c1d803e94f894b83d966379da4deb76f059a824af60705d42a8e9ad47c819f025159ee06bdd20fb6cadb958cdf91e9487d8715909ccd4714d874d5ce1ed42b26af4986e92c9488181e263d5ab1c5d9fc5f6b8ad06fa27a819cd3bc8bd16b53ae4fc07272f26003208f7254f5168e5b8edd1916feaf5cb222f42fd2744657dcb96024e161141bb928c14413de5b999017db4ae6f1edd2d2e26011fe84f81576263851cff7bf1308cf8487485b7dc6edee670eabba6440c36f1ee3f65947d669fc2fb381713fc26f000dc71d11abcb341ee0bf242dbbc346a07859f118de678820e0730cffd697093 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0156 :
    betaHardy (catalogLo (155 : Fin 1000)) * betaHardy (catalogHi (155 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
