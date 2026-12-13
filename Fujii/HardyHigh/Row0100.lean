import Fujii.HardyHigh.Row0100Part00
import Fujii.HardyHigh.Row0100Part01
import Fujii.HardyHigh.Row0100Part02
import Fujii.HardyHigh.Row0100Part03
import Fujii.HardyHigh.Row0100Part04
import Fujii.HardyHigh.Row0100Part05
import Fujii.HardyHigh.Row0100Part06
import Fujii.HardyHigh.Row0100Part07
import Fujii.HardyHigh.Row0100Part08
import Fujii.HardyHigh.Row0100Part09
import Fujii.HardyHigh.Row0100Part10
import Fujii.HardyHigh.Row0100Part11
import Fujii.HardyHigh.Row0100Part12
import Fujii.HardyHigh.Row0100Part13
import Fujii.HardyHigh.Row0100Part14
import Fujii.HardyHigh.Row0100Part15
import Fujii.HardyHigh.Row0100Part16
import Fujii.HardyHigh.Row0100Part17
import Fujii.HardyHigh.Row0100Part18
import Fujii.HardyHigh.Row0100Part19
import Fujii.HardyHigh.Row0100Part20
import Fujii.HardyHigh.Row0100Part21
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
  ⟨highNodesPart00, Row0100Part00.lo⟩,
  ⟨highNodesPart01, Row0100Part01.lo⟩,
  ⟨highNodesPart02, Row0100Part02.lo⟩,
  ⟨highNodesPart03, Row0100Part03.lo⟩,
  ⟨highNodesPart04, Row0100Part04.lo⟩,
  ⟨highNodesPart05, Row0100Part05.lo⟩,
  ⟨highNodesPart06, Row0100Part06.lo⟩,
  ⟨highNodesPart07, Row0100Part07.lo⟩,
  ⟨highNodesPart08, Row0100Part08.lo⟩,
  ⟨highNodesPart09, Row0100Part09.lo⟩,
  ⟨highNodesPart10, Row0100Part10.lo⟩,
  ⟨highNodesPart11, Row0100Part11.lo⟩,
  ⟨highNodesPart12, Row0100Part12.lo⟩,
  ⟨highNodesPart13, Row0100Part13.lo⟩,
  ⟨highNodesPart14, Row0100Part14.lo⟩,
  ⟨highNodesPart15, Row0100Part15.lo⟩,
  ⟨highNodesPart16, Row0100Part16.lo⟩,
  ⟨highNodesPart17, Row0100Part17.lo⟩,
  ⟨highNodesPart18, Row0100Part18.lo⟩,
  ⟨highNodesPart19, Row0100Part19.lo⟩,
  ⟨highNodesPart20, Row0100Part20.lo⟩,
  ⟨highNodesPart21, Row0100Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xaa0d16eefa3b975012cb3b486aa5f3f57cfb251b4f107ae64d6c0fa235a6b69c0d63b627faf830739794aaf2256b2c7c612b97e0bd32ba679a90f2544dc926aaeddbd62a2c9a554d74ba65c51093e58f6d02ae7ecc76af09d7f625cf20e339f1bc0f00f5e60dc62707b6f7efe87f9412f3de7e4179194f86228993879f94ce160beae8c811db6eedf6de05c422c5c0f753d3581c606812f9c5530f2efbab77ea0b99a5ff58a1dc82d4a611c5517f03d8aa81abd08e96618527578dd88b2f02d7ccf2030e5bddf46b000178eb6e0787018c9d5ac7cd17fd0ec9c20c58a98e5e4c61c3e8f4452b7c009fa4033d457b7ab95cfa8978f4ffd601b315b8ada330b36dd02810088d5657ce0ed094aac31dbec94e1abd37f05b55af8c01a895b809df763236aed08f791742b235b08a8ece3a237e3962f1986675e60eb9f0dfa81b018fa49c6c6d444c4867eb7906e7ecb78ac7f6cfe178bd99204b79fff0307def3505b2d8266352607bab0681abf79f93203f8bd4f9b995d161e263d27770488831cc90903fa2c0ba9c674203702812c8bd44fa66d17e9a363a172fcce015a1dcf99851cf30ff56d53a19073baaf6eb231559b4 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0100Part00.lo_sum,
    Row0100Part01.lo_sum,
    Row0100Part02.lo_sum,
    Row0100Part03.lo_sum,
    Row0100Part04.lo_sum,
    Row0100Part05.lo_sum,
    Row0100Part06.lo_sum,
    Row0100Part07.lo_sum,
    Row0100Part08.lo_sum,
    Row0100Part09.lo_sum,
    Row0100Part10.lo_sum,
    Row0100Part11.lo_sum,
    Row0100Part12.lo_sum,
    Row0100Part13.lo_sum,
    Row0100Part14.lo_sum,
    Row0100Part15.lo_sum,
    Row0100Part16.lo_sum,
    Row0100Part17.lo_sum,
    Row0100Part18.lo_sum,
    Row0100Part19.lo_sum,
    Row0100Part20.lo_sum,
    Row0100Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0100Part00.hi⟩,
  ⟨highNodesPart01, Row0100Part01.hi⟩,
  ⟨highNodesPart02, Row0100Part02.hi⟩,
  ⟨highNodesPart03, Row0100Part03.hi⟩,
  ⟨highNodesPart04, Row0100Part04.hi⟩,
  ⟨highNodesPart05, Row0100Part05.hi⟩,
  ⟨highNodesPart06, Row0100Part06.hi⟩,
  ⟨highNodesPart07, Row0100Part07.hi⟩,
  ⟨highNodesPart08, Row0100Part08.hi⟩,
  ⟨highNodesPart09, Row0100Part09.hi⟩,
  ⟨highNodesPart10, Row0100Part10.hi⟩,
  ⟨highNodesPart11, Row0100Part11.hi⟩,
  ⟨highNodesPart12, Row0100Part12.hi⟩,
  ⟨highNodesPart13, Row0100Part13.hi⟩,
  ⟨highNodesPart14, Row0100Part14.hi⟩,
  ⟨highNodesPart15, Row0100Part15.hi⟩,
  ⟨highNodesPart16, Row0100Part16.hi⟩,
  ⟨highNodesPart17, Row0100Part17.hi⟩,
  ⟨highNodesPart18, Row0100Part18.hi⟩,
  ⟨highNodesPart19, Row0100Part19.hi⟩,
  ⟨highNodesPart20, Row0100Part20.hi⟩,
  ⟨highNodesPart21, Row0100Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xaa0d16eefa3b975012cb3b486aa5f3f57cfb251b4f107ae64d6c0fa235a6b69c0d63b627faf830739794aaf2256b2c7c612b97e0bd32ba679a90f2544dc926aaeddbd62a2c9a554d74ba65c51093e58f6d02ae7ecc76af09d7f625cf20e339f1bc0f00f5e60dc62707b6f7efe87f9412f3de7e4179194f86228993879f94ce160beae8c811db6eedf6de05c422c5c0f753d3581c606812f9c5530f2efbab77ea0b99a5ff58a1dc82d4a611c5517f03d8aa81abd08e96618527578dd88b2f02d7ccf2030e5bddf46b000178eb6e0787018c9d5ac7cd17fd0ec9c20c58a98e5e4c61c3e8f4452b7c009fa4033d457b7ab95cfa8978f4ffd601b315b8ada330b36dd02810088d5657ce0ed094aac31dbec94e1abd37f05b55af8c01a895b809df763236aed08f791742b235b08a8ece3a237e3962f1986675e60eb9f0dfa81b018fa49c6c6d444c4867eb7906e7ecb78ac7f6cfe178bd99204b79fff0307def3505b2d8266352607bab0681abf79f93203f8bd4f9b995d161e263d27770488831cc90903fa2c0ba9c674203702812c8bd44fa66d17e9a363a172fcce015a1dcf99851cf30ff56d53a19073baaf6eb231559b9 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0100Part00.hi_sum,
    Row0100Part01.hi_sum,
    Row0100Part02.hi_sum,
    Row0100Part03.hi_sum,
    Row0100Part04.hi_sum,
    Row0100Part05.hi_sum,
    Row0100Part06.hi_sum,
    Row0100Part07.hi_sum,
    Row0100Part08.hi_sum,
    Row0100Part09.hi_sum,
    Row0100Part10.hi_sum,
    Row0100Part11.hi_sum,
    Row0100Part12.hi_sum,
    Row0100Part13.hi_sum,
    Row0100Part14.hi_sum,
    Row0100Part15.hi_sum,
    Row0100Part16.hi_sum,
    Row0100Part17.hi_sum,
    Row0100Part18.hi_sum,
    Row0100Part19.hi_sum,
    Row0100Part20.hi_sum,
    Row0100Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (99 : Fin 1000) = true := by
  have hlo : (rowAt (99 : Fin 1000).val).lo = 0xaa0d16eefa3b975012cb3b486aa5f3f57cfb251b4f107ae64d6c0fa235a6b69c0d63b627faf830739794aaf2256b2c7c612b97e0bd32ba679a90f2544dc926aaeddbd62a2c9a554d74ba65c51093e58f6d02ae7ecc76af09d7f625cf20e339f1bc0f00f5e60dc62707b6f7efe87f9412f3de7e4179194f86228993879f94ce160beae8c811db6eedf6de05c422c5c0f753d3581c606812f9c5530f2efbab77ea0b99a5ff58a1dc82d4a611c5517f03d8aa81abd08e96618527578dd88b2f02d7ccf2030e5bddf46b000178eb6e0787018c9d5ac7cd17fd0ec9c20c58a98e5e4c61c3e8f4452b7c009fa4033d457b7ab95cfa8978f4ffd601b315b8ada330b36dd02810088d5657ce0ed094aac31dbec94e1abd37f05b55af8c01a895b809df763236aed08f791742b235b08a8ece3a237e3962f1986675e60eb9f0dfa81b018fa49c6c6d444c4867eb7906e7ecb78ac7f6cfe178bd99204b79fff0307def3505b2d8266352607bab0681abf79f93203f8bd4f9b995d161e263d27770488831cc90903fa2c0ba9c674203702812c8bd44fa66d17e9a363a172fcce015a1dcf99851cf30ff56d53a19073baaf6eb231559b4 := by decide +kernel
  have hden : bracketDen (focusAt (99 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xaa0d16eefa3b975012cb3b486aa5f3f57cfb251b4f107ae64d6c0fa235a6b69c0d63b627faf830739794aaf2256b2c7c612b97e0bd32ba679a90f2544dc926aaeddbd62a2c9a554d74ba65c51093e58f6d02ae7ecc76af09d7f625cf20e339f1bc0f00f5e60dc62707b6f7efe87f9412f3de7e4179194f86228993879f94ce160beae8c811db6eedf6de05c422c5c0f753d3581c606812f9c5530f2efbab77ea0b99a5ff58a1dc82d4a611c5517f03d8aa81abd08e96618527578dd88b2f02d7ccf2030e5bddf46b000178eb6e0787018c9d5ac7cd17fd0ec9c20c58a98e5e4c61c3e8f4452b7c009fa4033d457b7ab95cfa8978f4ffd601b315b8ada330b36dd02810088d5657ce0ed094aac31dbec94e1abd37f05b55af8c01a895b809df763236aed08f791742b235b08a8ece3a237e3962f1986675e60eb9f0dfa81b018fa49c6c6d444c4867eb7906e7ecb78ac7f6cfe178bd99204b79fff0307def3505b2d8266352607bab0681abf79f93203f8bd4f9b995d161e263d27770488831cc90903fa2c0ba9c674203702812c8bd44fa66d17e9a363a172fcce015a1dcf99851cf30ff56d53a19073baaf6eb231559b4 : ℤ) + 5 = 0xaa0d16eefa3b975012cb3b486aa5f3f57cfb251b4f107ae64d6c0fa235a6b69c0d63b627faf830739794aaf2256b2c7c612b97e0bd32ba679a90f2544dc926aaeddbd62a2c9a554d74ba65c51093e58f6d02ae7ecc76af09d7f625cf20e339f1bc0f00f5e60dc62707b6f7efe87f9412f3de7e4179194f86228993879f94ce160beae8c811db6eedf6de05c422c5c0f753d3581c606812f9c5530f2efbab77ea0b99a5ff58a1dc82d4a611c5517f03d8aa81abd08e96618527578dd88b2f02d7ccf2030e5bddf46b000178eb6e0787018c9d5ac7cd17fd0ec9c20c58a98e5e4c61c3e8f4452b7c009fa4033d457b7ab95cfa8978f4ffd601b315b8ada330b36dd02810088d5657ce0ed094aac31dbec94e1abd37f05b55af8c01a895b809df763236aed08f791742b235b08a8ece3a237e3962f1986675e60eb9f0dfa81b018fa49c6c6d444c4867eb7906e7ecb78ac7f6cfe178bd99204b79fff0307def3505b2d8266352607bab0681abf79f93203f8bd4f9b995d161e263d27770488831cc90903fa2c0ba9c674203702812c8bd44fa66d17e9a363a172fcce015a1dcf99851cf30ff56d53a19073baaf6eb231559b9 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0100 :
    betaHardy (catalogLo (99 : Fin 1000)) * betaHardy (catalogHi (99 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
