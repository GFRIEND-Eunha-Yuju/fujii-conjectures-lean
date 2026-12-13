import Fujii.HardyHigh.Row0037Part00
import Fujii.HardyHigh.Row0037Part01
import Fujii.HardyHigh.Row0037Part02
import Fujii.HardyHigh.Row0037Part03
import Fujii.HardyHigh.Row0037Part04
import Fujii.HardyHigh.Row0037Part05
import Fujii.HardyHigh.Row0037Part06
import Fujii.HardyHigh.Row0037Part07
import Fujii.HardyHigh.Row0037Part08
import Fujii.HardyHigh.Row0037Part09
import Fujii.HardyHigh.Row0037Part10
import Fujii.HardyHigh.Row0037Part11
import Fujii.HardyHigh.Row0037Part12
import Fujii.HardyHigh.Row0037Part13
import Fujii.HardyHigh.Row0037Part14
import Fujii.HardyHigh.Row0037Part15
import Fujii.HardyHigh.Row0037Part16
import Fujii.HardyHigh.Row0037Part17
import Fujii.HardyHigh.Row0037Part18
import Fujii.HardyHigh.Row0037Part19
import Fujii.HardyHigh.Row0037Part20
import Fujii.HardyHigh.Row0037Part21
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
  ⟨highNodesPart00, Row0037Part00.lo⟩,
  ⟨highNodesPart01, Row0037Part01.lo⟩,
  ⟨highNodesPart02, Row0037Part02.lo⟩,
  ⟨highNodesPart03, Row0037Part03.lo⟩,
  ⟨highNodesPart04, Row0037Part04.lo⟩,
  ⟨highNodesPart05, Row0037Part05.lo⟩,
  ⟨highNodesPart06, Row0037Part06.lo⟩,
  ⟨highNodesPart07, Row0037Part07.lo⟩,
  ⟨highNodesPart08, Row0037Part08.lo⟩,
  ⟨highNodesPart09, Row0037Part09.lo⟩,
  ⟨highNodesPart10, Row0037Part10.lo⟩,
  ⟨highNodesPart11, Row0037Part11.lo⟩,
  ⟨highNodesPart12, Row0037Part12.lo⟩,
  ⟨highNodesPart13, Row0037Part13.lo⟩,
  ⟨highNodesPart14, Row0037Part14.lo⟩,
  ⟨highNodesPart15, Row0037Part15.lo⟩,
  ⟨highNodesPart16, Row0037Part16.lo⟩,
  ⟨highNodesPart17, Row0037Part17.lo⟩,
  ⟨highNodesPart18, Row0037Part18.lo⟩,
  ⟨highNodesPart19, Row0037Part19.lo⟩,
  ⟨highNodesPart20, Row0037Part20.lo⟩,
  ⟨highNodesPart21, Row0037Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x4ecf5c0cadd2cd9b27af078831feae122293b48a2306a2a594ed6de62ef5d84fea9c8d9b2c3110016169203810b9f1df69aacf1e93f4c66e9e7219ad06cf169ef4fb07acf8c852a9c8dd692c9074244ace0f8d37ae3c72f4a9b0bfccfc8d6ed5b313487aa91f17643c0030f10e4e17b3d6a9d86ea33aeed39b67a700123a855bcc5d0ddfb3535da0be9689bece9097b9805925d5c8f2bad1f803da5814c677ffb2683b9ec22aa9d9abceda3733152f73c78bf662a16d496477b7de02573cdc52d839c99f236ff8c5405f5a5645d9ec2889693f068ce38b6a3814215d7fd54e2833a2065ff02f000edc319e4400626a7c6380e2b2b101fd026d76201753a0c72101201944f2f231cf56330f6fbfc560adbbf3561157aa8afa2a0d678da1d28a72089a60431596534cb82401ee525d6dfa6becb62cfac25d710d6928530e1bc4979496511f96ad61c75e29f5b0ba038cd6afaaf00bef6ea18292221fd111213997ca73f18d290d2fbbef40cce23430e1a096cc7a4761c7f33bf627ec5d9025457ee9eb6b83ec45c9ebabb1fc78e51849d966f1faecdd8080ac07f333dd0f73a0fb6a0b02cf20000659a1d1d52ad8be92e0c8 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0037Part00.lo_sum,
    Row0037Part01.lo_sum,
    Row0037Part02.lo_sum,
    Row0037Part03.lo_sum,
    Row0037Part04.lo_sum,
    Row0037Part05.lo_sum,
    Row0037Part06.lo_sum,
    Row0037Part07.lo_sum,
    Row0037Part08.lo_sum,
    Row0037Part09.lo_sum,
    Row0037Part10.lo_sum,
    Row0037Part11.lo_sum,
    Row0037Part12.lo_sum,
    Row0037Part13.lo_sum,
    Row0037Part14.lo_sum,
    Row0037Part15.lo_sum,
    Row0037Part16.lo_sum,
    Row0037Part17.lo_sum,
    Row0037Part18.lo_sum,
    Row0037Part19.lo_sum,
    Row0037Part20.lo_sum,
    Row0037Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0037Part00.hi⟩,
  ⟨highNodesPart01, Row0037Part01.hi⟩,
  ⟨highNodesPart02, Row0037Part02.hi⟩,
  ⟨highNodesPart03, Row0037Part03.hi⟩,
  ⟨highNodesPart04, Row0037Part04.hi⟩,
  ⟨highNodesPart05, Row0037Part05.hi⟩,
  ⟨highNodesPart06, Row0037Part06.hi⟩,
  ⟨highNodesPart07, Row0037Part07.hi⟩,
  ⟨highNodesPart08, Row0037Part08.hi⟩,
  ⟨highNodesPart09, Row0037Part09.hi⟩,
  ⟨highNodesPart10, Row0037Part10.hi⟩,
  ⟨highNodesPart11, Row0037Part11.hi⟩,
  ⟨highNodesPart12, Row0037Part12.hi⟩,
  ⟨highNodesPart13, Row0037Part13.hi⟩,
  ⟨highNodesPart14, Row0037Part14.hi⟩,
  ⟨highNodesPart15, Row0037Part15.hi⟩,
  ⟨highNodesPart16, Row0037Part16.hi⟩,
  ⟨highNodesPart17, Row0037Part17.hi⟩,
  ⟨highNodesPart18, Row0037Part18.hi⟩,
  ⟨highNodesPart19, Row0037Part19.hi⟩,
  ⟨highNodesPart20, Row0037Part20.hi⟩,
  ⟨highNodesPart21, Row0037Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x4ecf5c0cadd2cd9b27af078831feae122293b48a2306a2a594ed6de62ef5d84fea9c8d9b2c3110016169203810b9f1df69aacf1e93f4c66e9e7219ad06cf169ef4fb07acf8c852a9c8dd692c9074244ace0f8d37ae3c72f4a9b0bfccfc8d6ed5b313487aa91f17643c0030f10e4e17b3d6a9d86ea33aeed39b67a700123a855bcc5d0ddfb3535da0be9689bece9097b9805925d5c8f2bad1f803da5814c677ffb2683b9ec22aa9d9abceda3733152f73c78bf662a16d496477b7de02573cdc52d839c99f236ff8c5405f5a5645d9ec2889693f068ce38b6a3814215d7fd54e2833a2065ff02f000edc319e4400626a7c6380e2b2b101fd026d76201753a0c72101201944f2f231cf56330f6fbfc560adbbf3561157aa8afa2a0d678da1d28a72089a60431596534cb82401ee525d6dfa6becb62cfac25d710d6928530e1bc4979496511f96ad61c75e29f5b0ba038cd6afaaf00bef6ea18292221fd111213997ca73f18d290d2fbbef40cce23430e1a096cc7a4761c7f33bf627ec5d9025457ee9eb6b83ec45c9ebabb1fc78e51849d966f1faecdd8080ac07f333dd0f73a0fb6a0b02cf20000659a1d1d52ad8be92e0cd (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0037Part00.hi_sum,
    Row0037Part01.hi_sum,
    Row0037Part02.hi_sum,
    Row0037Part03.hi_sum,
    Row0037Part04.hi_sum,
    Row0037Part05.hi_sum,
    Row0037Part06.hi_sum,
    Row0037Part07.hi_sum,
    Row0037Part08.hi_sum,
    Row0037Part09.hi_sum,
    Row0037Part10.hi_sum,
    Row0037Part11.hi_sum,
    Row0037Part12.hi_sum,
    Row0037Part13.hi_sum,
    Row0037Part14.hi_sum,
    Row0037Part15.hi_sum,
    Row0037Part16.hi_sum,
    Row0037Part17.hi_sum,
    Row0037Part18.hi_sum,
    Row0037Part19.hi_sum,
    Row0037Part20.hi_sum,
    Row0037Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (36 : Fin 1000) = true := by
  have hlo : (rowAt (36 : Fin 1000).val).lo = 0x4ecf5c0cadd2cd9b27af078831feae122293b48a2306a2a594ed6de62ef5d84fea9c8d9b2c3110016169203810b9f1df69aacf1e93f4c66e9e7219ad06cf169ef4fb07acf8c852a9c8dd692c9074244ace0f8d37ae3c72f4a9b0bfccfc8d6ed5b313487aa91f17643c0030f10e4e17b3d6a9d86ea33aeed39b67a700123a855bcc5d0ddfb3535da0be9689bece9097b9805925d5c8f2bad1f803da5814c677ffb2683b9ec22aa9d9abceda3733152f73c78bf662a16d496477b7de02573cdc52d839c99f236ff8c5405f5a5645d9ec2889693f068ce38b6a3814215d7fd54e2833a2065ff02f000edc319e4400626a7c6380e2b2b101fd026d76201753a0c72101201944f2f231cf56330f6fbfc560adbbf3561157aa8afa2a0d678da1d28a72089a60431596534cb82401ee525d6dfa6becb62cfac25d710d6928530e1bc4979496511f96ad61c75e29f5b0ba038cd6afaaf00bef6ea18292221fd111213997ca73f18d290d2fbbef40cce23430e1a096cc7a4761c7f33bf627ec5d9025457ee9eb6b83ec45c9ebabb1fc78e51849d966f1faecdd8080ac07f333dd0f73a0fb6a0b02cf20000659a1d1d52ad8be92e0c8 := by decide +kernel
  have hden : bracketDen (focusAt (36 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x4ecf5c0cadd2cd9b27af078831feae122293b48a2306a2a594ed6de62ef5d84fea9c8d9b2c3110016169203810b9f1df69aacf1e93f4c66e9e7219ad06cf169ef4fb07acf8c852a9c8dd692c9074244ace0f8d37ae3c72f4a9b0bfccfc8d6ed5b313487aa91f17643c0030f10e4e17b3d6a9d86ea33aeed39b67a700123a855bcc5d0ddfb3535da0be9689bece9097b9805925d5c8f2bad1f803da5814c677ffb2683b9ec22aa9d9abceda3733152f73c78bf662a16d496477b7de02573cdc52d839c99f236ff8c5405f5a5645d9ec2889693f068ce38b6a3814215d7fd54e2833a2065ff02f000edc319e4400626a7c6380e2b2b101fd026d76201753a0c72101201944f2f231cf56330f6fbfc560adbbf3561157aa8afa2a0d678da1d28a72089a60431596534cb82401ee525d6dfa6becb62cfac25d710d6928530e1bc4979496511f96ad61c75e29f5b0ba038cd6afaaf00bef6ea18292221fd111213997ca73f18d290d2fbbef40cce23430e1a096cc7a4761c7f33bf627ec5d9025457ee9eb6b83ec45c9ebabb1fc78e51849d966f1faecdd8080ac07f333dd0f73a0fb6a0b02cf20000659a1d1d52ad8be92e0c8 : ℤ) + 5 = 0x4ecf5c0cadd2cd9b27af078831feae122293b48a2306a2a594ed6de62ef5d84fea9c8d9b2c3110016169203810b9f1df69aacf1e93f4c66e9e7219ad06cf169ef4fb07acf8c852a9c8dd692c9074244ace0f8d37ae3c72f4a9b0bfccfc8d6ed5b313487aa91f17643c0030f10e4e17b3d6a9d86ea33aeed39b67a700123a855bcc5d0ddfb3535da0be9689bece9097b9805925d5c8f2bad1f803da5814c677ffb2683b9ec22aa9d9abceda3733152f73c78bf662a16d496477b7de02573cdc52d839c99f236ff8c5405f5a5645d9ec2889693f068ce38b6a3814215d7fd54e2833a2065ff02f000edc319e4400626a7c6380e2b2b101fd026d76201753a0c72101201944f2f231cf56330f6fbfc560adbbf3561157aa8afa2a0d678da1d28a72089a60431596534cb82401ee525d6dfa6becb62cfac25d710d6928530e1bc4979496511f96ad61c75e29f5b0ba038cd6afaaf00bef6ea18292221fd111213997ca73f18d290d2fbbef40cce23430e1a096cc7a4761c7f33bf627ec5d9025457ee9eb6b83ec45c9ebabb1fc78e51849d966f1faecdd8080ac07f333dd0f73a0fb6a0b02cf20000659a1d1d52ad8be92e0cd by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0037 :
    betaHardy (catalogLo (36 : Fin 1000)) * betaHardy (catalogHi (36 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
