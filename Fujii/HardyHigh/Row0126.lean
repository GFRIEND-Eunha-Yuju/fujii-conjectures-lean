import Fujii.HardyHigh.Row0126Part00
import Fujii.HardyHigh.Row0126Part01
import Fujii.HardyHigh.Row0126Part02
import Fujii.HardyHigh.Row0126Part03
import Fujii.HardyHigh.Row0126Part04
import Fujii.HardyHigh.Row0126Part05
import Fujii.HardyHigh.Row0126Part06
import Fujii.HardyHigh.Row0126Part07
import Fujii.HardyHigh.Row0126Part08
import Fujii.HardyHigh.Row0126Part09
import Fujii.HardyHigh.Row0126Part10
import Fujii.HardyHigh.Row0126Part11
import Fujii.HardyHigh.Row0126Part12
import Fujii.HardyHigh.Row0126Part13
import Fujii.HardyHigh.Row0126Part14
import Fujii.HardyHigh.Row0126Part15
import Fujii.HardyHigh.Row0126Part16
import Fujii.HardyHigh.Row0126Part17
import Fujii.HardyHigh.Row0126Part18
import Fujii.HardyHigh.Row0126Part19
import Fujii.HardyHigh.Row0126Part20
import Fujii.HardyHigh.Row0126Part21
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
  ⟨highNodesPart00, Row0126Part00.lo⟩,
  ⟨highNodesPart01, Row0126Part01.lo⟩,
  ⟨highNodesPart02, Row0126Part02.lo⟩,
  ⟨highNodesPart03, Row0126Part03.lo⟩,
  ⟨highNodesPart04, Row0126Part04.lo⟩,
  ⟨highNodesPart05, Row0126Part05.lo⟩,
  ⟨highNodesPart06, Row0126Part06.lo⟩,
  ⟨highNodesPart07, Row0126Part07.lo⟩,
  ⟨highNodesPart08, Row0126Part08.lo⟩,
  ⟨highNodesPart09, Row0126Part09.lo⟩,
  ⟨highNodesPart10, Row0126Part10.lo⟩,
  ⟨highNodesPart11, Row0126Part11.lo⟩,
  ⟨highNodesPart12, Row0126Part12.lo⟩,
  ⟨highNodesPart13, Row0126Part13.lo⟩,
  ⟨highNodesPart14, Row0126Part14.lo⟩,
  ⟨highNodesPart15, Row0126Part15.lo⟩,
  ⟨highNodesPart16, Row0126Part16.lo⟩,
  ⟨highNodesPart17, Row0126Part17.lo⟩,
  ⟨highNodesPart18, Row0126Part18.lo⟩,
  ⟨highNodesPart19, Row0126Part19.lo⟩,
  ⟨highNodesPart20, Row0126Part20.lo⟩,
  ⟨highNodesPart21, Row0126Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xcc3898183ae175b4099889318126531570bf83fc7788e09a446dc4a522d68a1af79b82144e89dada5bc706d0bf47718651fe9f4d0eb2c987c19f21bb2de64a25b4a9d13e81ff713b1377ec7468597aa4a4400f155ee15858ad47eb780187e67dd5b5773884b88bfeef71259943a66ab9857a65c79c36450c9686d77fbb62f97bc1dd3b2ce2cc227b400e8f51fc2141437cbcda91544788568c3561a1204f3fca31a67f8ed914031854044760d93eaa4f655e1fb5d57eac7fb0f1c2b8d5b5c691a897c0517f31ddca0841cd43cb9f3a6fbd48c502c3df44bc2e0733c6da7ddc0055c9d26e412b0f7d252e756894bc56f5a709840bc7d370afbcb703d3cb51698a5dab593c9570364fff54f9ce13534bc217ff6c39a910a1a3706087ec47749d41b756b268041da703b5a8ad21f2196a9ed5481c86260e47c77fea880738236d65c3753161b4b62774ea79190b5dedc601b3ef45536beeeca43905ee11a0be08e8020e0ea5db35a63876588656af8302c8ae3bd33198168b460802531f04012524f66ad55cc7cca04dcea994c9e904e4447fbd1c6d725d41175d63bf74c4bac7e7cd9b699c94f044848d37ed1a07abb473ae (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0126Part00.lo_sum,
    Row0126Part01.lo_sum,
    Row0126Part02.lo_sum,
    Row0126Part03.lo_sum,
    Row0126Part04.lo_sum,
    Row0126Part05.lo_sum,
    Row0126Part06.lo_sum,
    Row0126Part07.lo_sum,
    Row0126Part08.lo_sum,
    Row0126Part09.lo_sum,
    Row0126Part10.lo_sum,
    Row0126Part11.lo_sum,
    Row0126Part12.lo_sum,
    Row0126Part13.lo_sum,
    Row0126Part14.lo_sum,
    Row0126Part15.lo_sum,
    Row0126Part16.lo_sum,
    Row0126Part17.lo_sum,
    Row0126Part18.lo_sum,
    Row0126Part19.lo_sum,
    Row0126Part20.lo_sum,
    Row0126Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0126Part00.hi⟩,
  ⟨highNodesPart01, Row0126Part01.hi⟩,
  ⟨highNodesPart02, Row0126Part02.hi⟩,
  ⟨highNodesPart03, Row0126Part03.hi⟩,
  ⟨highNodesPart04, Row0126Part04.hi⟩,
  ⟨highNodesPart05, Row0126Part05.hi⟩,
  ⟨highNodesPart06, Row0126Part06.hi⟩,
  ⟨highNodesPart07, Row0126Part07.hi⟩,
  ⟨highNodesPart08, Row0126Part08.hi⟩,
  ⟨highNodesPart09, Row0126Part09.hi⟩,
  ⟨highNodesPart10, Row0126Part10.hi⟩,
  ⟨highNodesPart11, Row0126Part11.hi⟩,
  ⟨highNodesPart12, Row0126Part12.hi⟩,
  ⟨highNodesPart13, Row0126Part13.hi⟩,
  ⟨highNodesPart14, Row0126Part14.hi⟩,
  ⟨highNodesPart15, Row0126Part15.hi⟩,
  ⟨highNodesPart16, Row0126Part16.hi⟩,
  ⟨highNodesPart17, Row0126Part17.hi⟩,
  ⟨highNodesPart18, Row0126Part18.hi⟩,
  ⟨highNodesPart19, Row0126Part19.hi⟩,
  ⟨highNodesPart20, Row0126Part20.hi⟩,
  ⟨highNodesPart21, Row0126Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xcc3898183ae175b4099889318126531570bf83fc7788e09a446dc4a522d68a1af79b82144e89dada5bc706d0bf47718651fe9f4d0eb2c987c19f21bb2de64a25b4a9d13e81ff713b1377ec7468597aa4a4400f155ee15858ad47eb780187e67dd5b5773884b88bfeef71259943a66ab9857a65c79c36450c9686d77fbb62f97bc1dd3b2ce2cc227b400e8f51fc2141437cbcda91544788568c3561a1204f3fca31a67f8ed914031854044760d93eaa4f655e1fb5d57eac7fb0f1c2b8d5b5c691a897c0517f31ddca0841cd43cb9f3a6fbd48c502c3df44bc2e0733c6da7ddc0055c9d26e412b0f7d252e756894bc56f5a709840bc7d370afbcb703d3cb51698a5dab593c9570364fff54f9ce13534bc217ff6c39a910a1a3706087ec47749d41b756b268041da703b5a8ad21f2196a9ed5481c86260e47c77fea880738236d65c3753161b4b62774ea79190b5dedc601b3ef45536beeeca43905ee11a0be08e8020e0ea5db35a63876588656af8302c8ae3bd33198168b460802531f04012524f66ad55cc7cca04dcea994c9e904e4447fbd1c6d725d41175d63bf74c4bac7e7cd9b699c94f044848d37ed1a07abb473b3 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0126Part00.hi_sum,
    Row0126Part01.hi_sum,
    Row0126Part02.hi_sum,
    Row0126Part03.hi_sum,
    Row0126Part04.hi_sum,
    Row0126Part05.hi_sum,
    Row0126Part06.hi_sum,
    Row0126Part07.hi_sum,
    Row0126Part08.hi_sum,
    Row0126Part09.hi_sum,
    Row0126Part10.hi_sum,
    Row0126Part11.hi_sum,
    Row0126Part12.hi_sum,
    Row0126Part13.hi_sum,
    Row0126Part14.hi_sum,
    Row0126Part15.hi_sum,
    Row0126Part16.hi_sum,
    Row0126Part17.hi_sum,
    Row0126Part18.hi_sum,
    Row0126Part19.hi_sum,
    Row0126Part20.hi_sum,
    Row0126Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (125 : Fin 1000) = true := by
  have hlo : (rowAt (125 : Fin 1000).val).lo = 0xcc3898183ae175b4099889318126531570bf83fc7788e09a446dc4a522d68a1af79b82144e89dada5bc706d0bf47718651fe9f4d0eb2c987c19f21bb2de64a25b4a9d13e81ff713b1377ec7468597aa4a4400f155ee15858ad47eb780187e67dd5b5773884b88bfeef71259943a66ab9857a65c79c36450c9686d77fbb62f97bc1dd3b2ce2cc227b400e8f51fc2141437cbcda91544788568c3561a1204f3fca31a67f8ed914031854044760d93eaa4f655e1fb5d57eac7fb0f1c2b8d5b5c691a897c0517f31ddca0841cd43cb9f3a6fbd48c502c3df44bc2e0733c6da7ddc0055c9d26e412b0f7d252e756894bc56f5a709840bc7d370afbcb703d3cb51698a5dab593c9570364fff54f9ce13534bc217ff6c39a910a1a3706087ec47749d41b756b268041da703b5a8ad21f2196a9ed5481c86260e47c77fea880738236d65c3753161b4b62774ea79190b5dedc601b3ef45536beeeca43905ee11a0be08e8020e0ea5db35a63876588656af8302c8ae3bd33198168b460802531f04012524f66ad55cc7cca04dcea994c9e904e4447fbd1c6d725d41175d63bf74c4bac7e7cd9b699c94f044848d37ed1a07abb473ae := by decide +kernel
  have hden : bracketDen (focusAt (125 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xcc3898183ae175b4099889318126531570bf83fc7788e09a446dc4a522d68a1af79b82144e89dada5bc706d0bf47718651fe9f4d0eb2c987c19f21bb2de64a25b4a9d13e81ff713b1377ec7468597aa4a4400f155ee15858ad47eb780187e67dd5b5773884b88bfeef71259943a66ab9857a65c79c36450c9686d77fbb62f97bc1dd3b2ce2cc227b400e8f51fc2141437cbcda91544788568c3561a1204f3fca31a67f8ed914031854044760d93eaa4f655e1fb5d57eac7fb0f1c2b8d5b5c691a897c0517f31ddca0841cd43cb9f3a6fbd48c502c3df44bc2e0733c6da7ddc0055c9d26e412b0f7d252e756894bc56f5a709840bc7d370afbcb703d3cb51698a5dab593c9570364fff54f9ce13534bc217ff6c39a910a1a3706087ec47749d41b756b268041da703b5a8ad21f2196a9ed5481c86260e47c77fea880738236d65c3753161b4b62774ea79190b5dedc601b3ef45536beeeca43905ee11a0be08e8020e0ea5db35a63876588656af8302c8ae3bd33198168b460802531f04012524f66ad55cc7cca04dcea994c9e904e4447fbd1c6d725d41175d63bf74c4bac7e7cd9b699c94f044848d37ed1a07abb473ae : ℤ) + 5 = 0xcc3898183ae175b4099889318126531570bf83fc7788e09a446dc4a522d68a1af79b82144e89dada5bc706d0bf47718651fe9f4d0eb2c987c19f21bb2de64a25b4a9d13e81ff713b1377ec7468597aa4a4400f155ee15858ad47eb780187e67dd5b5773884b88bfeef71259943a66ab9857a65c79c36450c9686d77fbb62f97bc1dd3b2ce2cc227b400e8f51fc2141437cbcda91544788568c3561a1204f3fca31a67f8ed914031854044760d93eaa4f655e1fb5d57eac7fb0f1c2b8d5b5c691a897c0517f31ddca0841cd43cb9f3a6fbd48c502c3df44bc2e0733c6da7ddc0055c9d26e412b0f7d252e756894bc56f5a709840bc7d370afbcb703d3cb51698a5dab593c9570364fff54f9ce13534bc217ff6c39a910a1a3706087ec47749d41b756b268041da703b5a8ad21f2196a9ed5481c86260e47c77fea880738236d65c3753161b4b62774ea79190b5dedc601b3ef45536beeeca43905ee11a0be08e8020e0ea5db35a63876588656af8302c8ae3bd33198168b460802531f04012524f66ad55cc7cca04dcea994c9e904e4447fbd1c6d725d41175d63bf74c4bac7e7cd9b699c94f044848d37ed1a07abb473b3 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0126 :
    betaHardy (catalogLo (125 : Fin 1000)) * betaHardy (catalogHi (125 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
