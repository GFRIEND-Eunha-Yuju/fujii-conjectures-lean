import Fujii.HardyHigh.Row0089Part00
import Fujii.HardyHigh.Row0089Part01
import Fujii.HardyHigh.Row0089Part02
import Fujii.HardyHigh.Row0089Part03
import Fujii.HardyHigh.Row0089Part04
import Fujii.HardyHigh.Row0089Part05
import Fujii.HardyHigh.Row0089Part06
import Fujii.HardyHigh.Row0089Part07
import Fujii.HardyHigh.Row0089Part08
import Fujii.HardyHigh.Row0089Part09
import Fujii.HardyHigh.Row0089Part10
import Fujii.HardyHigh.Row0089Part11
import Fujii.HardyHigh.Row0089Part12
import Fujii.HardyHigh.Row0089Part13
import Fujii.HardyHigh.Row0089Part14
import Fujii.HardyHigh.Row0089Part15
import Fujii.HardyHigh.Row0089Part16
import Fujii.HardyHigh.Row0089Part17
import Fujii.HardyHigh.Row0089Part18
import Fujii.HardyHigh.Row0089Part19
import Fujii.HardyHigh.Row0089Part20
import Fujii.HardyHigh.Row0089Part21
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
  ⟨highNodesPart00, Row0089Part00.lo⟩,
  ⟨highNodesPart01, Row0089Part01.lo⟩,
  ⟨highNodesPart02, Row0089Part02.lo⟩,
  ⟨highNodesPart03, Row0089Part03.lo⟩,
  ⟨highNodesPart04, Row0089Part04.lo⟩,
  ⟨highNodesPart05, Row0089Part05.lo⟩,
  ⟨highNodesPart06, Row0089Part06.lo⟩,
  ⟨highNodesPart07, Row0089Part07.lo⟩,
  ⟨highNodesPart08, Row0089Part08.lo⟩,
  ⟨highNodesPart09, Row0089Part09.lo⟩,
  ⟨highNodesPart10, Row0089Part10.lo⟩,
  ⟨highNodesPart11, Row0089Part11.lo⟩,
  ⟨highNodesPart12, Row0089Part12.lo⟩,
  ⟨highNodesPart13, Row0089Part13.lo⟩,
  ⟨highNodesPart14, Row0089Part14.lo⟩,
  ⟨highNodesPart15, Row0089Part15.lo⟩,
  ⟨highNodesPart16, Row0089Part16.lo⟩,
  ⟨highNodesPart17, Row0089Part17.lo⟩,
  ⟨highNodesPart18, Row0089Part18.lo⟩,
  ⟨highNodesPart19, Row0089Part19.lo⟩,
  ⟨highNodesPart20, Row0089Part20.lo⟩,
  ⟨highNodesPart21, Row0089Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x9a935368017af8e1358dfa70a987d7a71d2c75a34650a53c6b833639d830b8b1d749fa56777cc7a3f2ba088a60e31938b85e140be216dc7ec0b6f74f741b63cb3fae88d5c0dee35663a969040a3195a6bd9550cf5e1d0863a28fe6c50389fcfbac501bf15fd74dc8ff290cfe3f16e483b32d94ab73385bcc9a00cea10a6e38136c48c9b3996944b24e33837283e35c140ceffe7a0867bf56f3803561b9f6a9ca1430ef8dfd71306f476497736f3a2f291ed9a845b4381a92475597aa4c1b53a94ca6adf964a26272169aa9d4b27771d4b1e5da970b3bb6013b453cdb63dc217f0cde81474d2c34063edc062bccd0796ee253f87c73b05a68a35e5d898a17d43334fe09df2847f4dca42c7dca52d4048b5545f61d48c43d6c016d889c771c964050a0cd59d71bc5119cd652dc326cf9b627a52dcc877e6e10d72e9b3efe17c2fd3d6cb150910a4075b3491c017d871f47194340c2d069d224cd23b70eb856f27645300c8e70f9dabfcb9102fa206cdf4dd098c5c1a592ad0cfcdc7c338143f43b86212601db15892d11e7d38964165807c61e8935a1e578db270599a065b7da2cdb849c2187e0c270e76a1e52a96a59d3c6 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0089Part00.lo_sum,
    Row0089Part01.lo_sum,
    Row0089Part02.lo_sum,
    Row0089Part03.lo_sum,
    Row0089Part04.lo_sum,
    Row0089Part05.lo_sum,
    Row0089Part06.lo_sum,
    Row0089Part07.lo_sum,
    Row0089Part08.lo_sum,
    Row0089Part09.lo_sum,
    Row0089Part10.lo_sum,
    Row0089Part11.lo_sum,
    Row0089Part12.lo_sum,
    Row0089Part13.lo_sum,
    Row0089Part14.lo_sum,
    Row0089Part15.lo_sum,
    Row0089Part16.lo_sum,
    Row0089Part17.lo_sum,
    Row0089Part18.lo_sum,
    Row0089Part19.lo_sum,
    Row0089Part20.lo_sum,
    Row0089Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0089Part00.hi⟩,
  ⟨highNodesPart01, Row0089Part01.hi⟩,
  ⟨highNodesPart02, Row0089Part02.hi⟩,
  ⟨highNodesPart03, Row0089Part03.hi⟩,
  ⟨highNodesPart04, Row0089Part04.hi⟩,
  ⟨highNodesPart05, Row0089Part05.hi⟩,
  ⟨highNodesPart06, Row0089Part06.hi⟩,
  ⟨highNodesPart07, Row0089Part07.hi⟩,
  ⟨highNodesPart08, Row0089Part08.hi⟩,
  ⟨highNodesPart09, Row0089Part09.hi⟩,
  ⟨highNodesPart10, Row0089Part10.hi⟩,
  ⟨highNodesPart11, Row0089Part11.hi⟩,
  ⟨highNodesPart12, Row0089Part12.hi⟩,
  ⟨highNodesPart13, Row0089Part13.hi⟩,
  ⟨highNodesPart14, Row0089Part14.hi⟩,
  ⟨highNodesPart15, Row0089Part15.hi⟩,
  ⟨highNodesPart16, Row0089Part16.hi⟩,
  ⟨highNodesPart17, Row0089Part17.hi⟩,
  ⟨highNodesPart18, Row0089Part18.hi⟩,
  ⟨highNodesPart19, Row0089Part19.hi⟩,
  ⟨highNodesPart20, Row0089Part20.hi⟩,
  ⟨highNodesPart21, Row0089Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x9a935368017af8e1358dfa70a987d7a71d2c75a34650a53c6b833639d830b8b1d749fa56777cc7a3f2ba088a60e31938b85e140be216dc7ec0b6f74f741b63cb3fae88d5c0dee35663a969040a3195a6bd9550cf5e1d0863a28fe6c50389fcfbac501bf15fd74dc8ff290cfe3f16e483b32d94ab73385bcc9a00cea10a6e38136c48c9b3996944b24e33837283e35c140ceffe7a0867bf56f3803561b9f6a9ca1430ef8dfd71306f476497736f3a2f291ed9a845b4381a92475597aa4c1b53a94ca6adf964a26272169aa9d4b27771d4b1e5da970b3bb6013b453cdb63dc217f0cde81474d2c34063edc062bccd0796ee253f87c73b05a68a35e5d898a17d43334fe09df2847f4dca42c7dca52d4048b5545f61d48c43d6c016d889c771c964050a0cd59d71bc5119cd652dc326cf9b627a52dcc877e6e10d72e9b3efe17c2fd3d6cb150910a4075b3491c017d871f47194340c2d069d224cd23b70eb856f27645300c8e70f9dabfcb9102fa206cdf4dd098c5c1a592ad0cfcdc7c338143f43b86212601db15892d11e7d38964165807c61e8935a1e578db270599a065b7da2cdb849c2187e0c270e76a1e52a96a59d3cb (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0089Part00.hi_sum,
    Row0089Part01.hi_sum,
    Row0089Part02.hi_sum,
    Row0089Part03.hi_sum,
    Row0089Part04.hi_sum,
    Row0089Part05.hi_sum,
    Row0089Part06.hi_sum,
    Row0089Part07.hi_sum,
    Row0089Part08.hi_sum,
    Row0089Part09.hi_sum,
    Row0089Part10.hi_sum,
    Row0089Part11.hi_sum,
    Row0089Part12.hi_sum,
    Row0089Part13.hi_sum,
    Row0089Part14.hi_sum,
    Row0089Part15.hi_sum,
    Row0089Part16.hi_sum,
    Row0089Part17.hi_sum,
    Row0089Part18.hi_sum,
    Row0089Part19.hi_sum,
    Row0089Part20.hi_sum,
    Row0089Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (88 : Fin 1000) = true := by
  have hlo : (rowAt (88 : Fin 1000).val).lo = 0x9a935368017af8e1358dfa70a987d7a71d2c75a34650a53c6b833639d830b8b1d749fa56777cc7a3f2ba088a60e31938b85e140be216dc7ec0b6f74f741b63cb3fae88d5c0dee35663a969040a3195a6bd9550cf5e1d0863a28fe6c50389fcfbac501bf15fd74dc8ff290cfe3f16e483b32d94ab73385bcc9a00cea10a6e38136c48c9b3996944b24e33837283e35c140ceffe7a0867bf56f3803561b9f6a9ca1430ef8dfd71306f476497736f3a2f291ed9a845b4381a92475597aa4c1b53a94ca6adf964a26272169aa9d4b27771d4b1e5da970b3bb6013b453cdb63dc217f0cde81474d2c34063edc062bccd0796ee253f87c73b05a68a35e5d898a17d43334fe09df2847f4dca42c7dca52d4048b5545f61d48c43d6c016d889c771c964050a0cd59d71bc5119cd652dc326cf9b627a52dcc877e6e10d72e9b3efe17c2fd3d6cb150910a4075b3491c017d871f47194340c2d069d224cd23b70eb856f27645300c8e70f9dabfcb9102fa206cdf4dd098c5c1a592ad0cfcdc7c338143f43b86212601db15892d11e7d38964165807c61e8935a1e578db270599a065b7da2cdb849c2187e0c270e76a1e52a96a59d3c6 := by decide +kernel
  have hden : bracketDen (focusAt (88 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x9a935368017af8e1358dfa70a987d7a71d2c75a34650a53c6b833639d830b8b1d749fa56777cc7a3f2ba088a60e31938b85e140be216dc7ec0b6f74f741b63cb3fae88d5c0dee35663a969040a3195a6bd9550cf5e1d0863a28fe6c50389fcfbac501bf15fd74dc8ff290cfe3f16e483b32d94ab73385bcc9a00cea10a6e38136c48c9b3996944b24e33837283e35c140ceffe7a0867bf56f3803561b9f6a9ca1430ef8dfd71306f476497736f3a2f291ed9a845b4381a92475597aa4c1b53a94ca6adf964a26272169aa9d4b27771d4b1e5da970b3bb6013b453cdb63dc217f0cde81474d2c34063edc062bccd0796ee253f87c73b05a68a35e5d898a17d43334fe09df2847f4dca42c7dca52d4048b5545f61d48c43d6c016d889c771c964050a0cd59d71bc5119cd652dc326cf9b627a52dcc877e6e10d72e9b3efe17c2fd3d6cb150910a4075b3491c017d871f47194340c2d069d224cd23b70eb856f27645300c8e70f9dabfcb9102fa206cdf4dd098c5c1a592ad0cfcdc7c338143f43b86212601db15892d11e7d38964165807c61e8935a1e578db270599a065b7da2cdb849c2187e0c270e76a1e52a96a59d3c6 : ℤ) + 5 = 0x9a935368017af8e1358dfa70a987d7a71d2c75a34650a53c6b833639d830b8b1d749fa56777cc7a3f2ba088a60e31938b85e140be216dc7ec0b6f74f741b63cb3fae88d5c0dee35663a969040a3195a6bd9550cf5e1d0863a28fe6c50389fcfbac501bf15fd74dc8ff290cfe3f16e483b32d94ab73385bcc9a00cea10a6e38136c48c9b3996944b24e33837283e35c140ceffe7a0867bf56f3803561b9f6a9ca1430ef8dfd71306f476497736f3a2f291ed9a845b4381a92475597aa4c1b53a94ca6adf964a26272169aa9d4b27771d4b1e5da970b3bb6013b453cdb63dc217f0cde81474d2c34063edc062bccd0796ee253f87c73b05a68a35e5d898a17d43334fe09df2847f4dca42c7dca52d4048b5545f61d48c43d6c016d889c771c964050a0cd59d71bc5119cd652dc326cf9b627a52dcc877e6e10d72e9b3efe17c2fd3d6cb150910a4075b3491c017d871f47194340c2d069d224cd23b70eb856f27645300c8e70f9dabfcb9102fa206cdf4dd098c5c1a592ad0cfcdc7c338143f43b86212601db15892d11e7d38964165807c61e8935a1e578db270599a065b7da2cdb849c2187e0c270e76a1e52a96a59d3cb by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0089 :
    betaHardy (catalogLo (88 : Fin 1000)) * betaHardy (catalogHi (88 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
