import Fujii.HardyHigh.Row0019Part00
import Fujii.HardyHigh.Row0019Part01
import Fujii.HardyHigh.Row0019Part02
import Fujii.HardyHigh.Row0019Part03
import Fujii.HardyHigh.Row0019Part04
import Fujii.HardyHigh.Row0019Part05
import Fujii.HardyHigh.Row0019Part06
import Fujii.HardyHigh.Row0019Part07
import Fujii.HardyHigh.Row0019Part08
import Fujii.HardyHigh.Row0019Part09
import Fujii.HardyHigh.Row0019Part10
import Fujii.HardyHigh.Row0019Part11
import Fujii.HardyHigh.Row0019Part12
import Fujii.HardyHigh.Row0019Part13
import Fujii.HardyHigh.Row0019Part14
import Fujii.HardyHigh.Row0019Part15
import Fujii.HardyHigh.Row0019Part16
import Fujii.HardyHigh.Row0019Part17
import Fujii.HardyHigh.Row0019Part18
import Fujii.HardyHigh.Row0019Part19
import Fujii.HardyHigh.Row0019Part20
import Fujii.HardyHigh.Row0019Part21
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
  ⟨highNodesPart00, Row0019Part00.lo⟩,
  ⟨highNodesPart01, Row0019Part01.lo⟩,
  ⟨highNodesPart02, Row0019Part02.lo⟩,
  ⟨highNodesPart03, Row0019Part03.lo⟩,
  ⟨highNodesPart04, Row0019Part04.lo⟩,
  ⟨highNodesPart05, Row0019Part05.lo⟩,
  ⟨highNodesPart06, Row0019Part06.lo⟩,
  ⟨highNodesPart07, Row0019Part07.lo⟩,
  ⟨highNodesPart08, Row0019Part08.lo⟩,
  ⟨highNodesPart09, Row0019Part09.lo⟩,
  ⟨highNodesPart10, Row0019Part10.lo⟩,
  ⟨highNodesPart11, Row0019Part11.lo⟩,
  ⟨highNodesPart12, Row0019Part12.lo⟩,
  ⟨highNodesPart13, Row0019Part13.lo⟩,
  ⟨highNodesPart14, Row0019Part14.lo⟩,
  ⟨highNodesPart15, Row0019Part15.lo⟩,
  ⟨highNodesPart16, Row0019Part16.lo⟩,
  ⟨highNodesPart17, Row0019Part17.lo⟩,
  ⟨highNodesPart18, Row0019Part18.lo⟩,
  ⟨highNodesPart19, Row0019Part19.lo⟩,
  ⟨highNodesPart20, Row0019Part20.lo⟩,
  ⟨highNodesPart21, Row0019Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x2fbdd7069094adb9b05d9a8b0bb4070f721869670378f4b0b1f0401dbfb56f5f43d1d74b27f3eefc133c0a524af1dd7c86a5e06ae24b4dd93417585352819db5dbd13c0b324eb5dffe4bdc4f29d0dcc5c8a496a4fa103889cb6bd3e3b9179a3350a6d37a67299364488ec98e911e948b3dc2989ad51d4b97a12ae51a2586233874d396903df11404aac8cccb075478469ce1526735c28abcab4bf9cce00f58170e8cb8526d74d053a0f5726ec6299d48f4157d205ea8f9ed0294d7ec26862f960d2c77a1ca94da0c8c515428cc57ec5fddab55bf272b3225520fcfd80fd46e03a47b8f227b10ef76c5461a21bdeac6c16f2069f3e170dd9540e88b5255a8870670516f57ffb532a2819b755e287bcc96a960963502253c5f44a3ac70620a54c44d1986dd569caba1effcba440e2e5a88fcd1386ef02c76d16a1f79a5c6874197c8f01173b706135268c25e8afc6e2bda9f82d9475a4b3c4e55bdb240e692a5b368b289843bb2b6b7c9188861d0629e18a19694e3327d20be10480fd809b25048edb90294b513a0ded6e3667e45f6236fe3e937be817dee9f0937aab2637e911f85741a8cfba3f3ef41ce4baeab562dd452 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0019Part00.lo_sum,
    Row0019Part01.lo_sum,
    Row0019Part02.lo_sum,
    Row0019Part03.lo_sum,
    Row0019Part04.lo_sum,
    Row0019Part05.lo_sum,
    Row0019Part06.lo_sum,
    Row0019Part07.lo_sum,
    Row0019Part08.lo_sum,
    Row0019Part09.lo_sum,
    Row0019Part10.lo_sum,
    Row0019Part11.lo_sum,
    Row0019Part12.lo_sum,
    Row0019Part13.lo_sum,
    Row0019Part14.lo_sum,
    Row0019Part15.lo_sum,
    Row0019Part16.lo_sum,
    Row0019Part17.lo_sum,
    Row0019Part18.lo_sum,
    Row0019Part19.lo_sum,
    Row0019Part20.lo_sum,
    Row0019Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0019Part00.hi⟩,
  ⟨highNodesPart01, Row0019Part01.hi⟩,
  ⟨highNodesPart02, Row0019Part02.hi⟩,
  ⟨highNodesPart03, Row0019Part03.hi⟩,
  ⟨highNodesPart04, Row0019Part04.hi⟩,
  ⟨highNodesPart05, Row0019Part05.hi⟩,
  ⟨highNodesPart06, Row0019Part06.hi⟩,
  ⟨highNodesPart07, Row0019Part07.hi⟩,
  ⟨highNodesPart08, Row0019Part08.hi⟩,
  ⟨highNodesPart09, Row0019Part09.hi⟩,
  ⟨highNodesPart10, Row0019Part10.hi⟩,
  ⟨highNodesPart11, Row0019Part11.hi⟩,
  ⟨highNodesPart12, Row0019Part12.hi⟩,
  ⟨highNodesPart13, Row0019Part13.hi⟩,
  ⟨highNodesPart14, Row0019Part14.hi⟩,
  ⟨highNodesPart15, Row0019Part15.hi⟩,
  ⟨highNodesPart16, Row0019Part16.hi⟩,
  ⟨highNodesPart17, Row0019Part17.hi⟩,
  ⟨highNodesPart18, Row0019Part18.hi⟩,
  ⟨highNodesPart19, Row0019Part19.hi⟩,
  ⟨highNodesPart20, Row0019Part20.hi⟩,
  ⟨highNodesPart21, Row0019Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x2fbdd7069094adb9b05d9a8b0bb4070f721869670378f4b0b1f0401dbfb56f5f43d1d74b27f3eefc133c0a524af1dd7c86a5e06ae24b4dd93417585352819db5dbd13c0b324eb5dffe4bdc4f29d0dcc5c8a496a4fa103889cb6bd3e3b9179a3350a6d37a67299364488ec98e911e948b3dc2989ad51d4b97a12ae51a2586233874d396903df11404aac8cccb075478469ce1526735c28abcab4bf9cce00f58170e8cb8526d74d053a0f5726ec6299d48f4157d205ea8f9ed0294d7ec26862f960d2c77a1ca94da0c8c515428cc57ec5fddab55bf272b3225520fcfd80fd46e03a47b8f227b10ef76c5461a21bdeac6c16f2069f3e170dd9540e88b5255a8870670516f57ffb532a2819b755e287bcc96a960963502253c5f44a3ac70620a54c44d1986dd569caba1effcba440e2e5a88fcd1386ef02c76d16a1f79a5c6874197c8f01173b706135268c25e8afc6e2bda9f82d9475a4b3c4e55bdb240e692a5b368b289843bb2b6b7c9188861d0629e18a19694e3327d20be10480fd809b25048edb90294b513a0ded6e3667e45f6236fe3e937be817dee9f0937aab2637e911f85741a8cfba3f3ef41ce4baeab562dd457 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0019Part00.hi_sum,
    Row0019Part01.hi_sum,
    Row0019Part02.hi_sum,
    Row0019Part03.hi_sum,
    Row0019Part04.hi_sum,
    Row0019Part05.hi_sum,
    Row0019Part06.hi_sum,
    Row0019Part07.hi_sum,
    Row0019Part08.hi_sum,
    Row0019Part09.hi_sum,
    Row0019Part10.hi_sum,
    Row0019Part11.hi_sum,
    Row0019Part12.hi_sum,
    Row0019Part13.hi_sum,
    Row0019Part14.hi_sum,
    Row0019Part15.hi_sum,
    Row0019Part16.hi_sum,
    Row0019Part17.hi_sum,
    Row0019Part18.hi_sum,
    Row0019Part19.hi_sum,
    Row0019Part20.hi_sum,
    Row0019Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (18 : Fin 1000) = true := by
  have hlo : (rowAt (18 : Fin 1000).val).lo = 0x2fbdd7069094adb9b05d9a8b0bb4070f721869670378f4b0b1f0401dbfb56f5f43d1d74b27f3eefc133c0a524af1dd7c86a5e06ae24b4dd93417585352819db5dbd13c0b324eb5dffe4bdc4f29d0dcc5c8a496a4fa103889cb6bd3e3b9179a3350a6d37a67299364488ec98e911e948b3dc2989ad51d4b97a12ae51a2586233874d396903df11404aac8cccb075478469ce1526735c28abcab4bf9cce00f58170e8cb8526d74d053a0f5726ec6299d48f4157d205ea8f9ed0294d7ec26862f960d2c77a1ca94da0c8c515428cc57ec5fddab55bf272b3225520fcfd80fd46e03a47b8f227b10ef76c5461a21bdeac6c16f2069f3e170dd9540e88b5255a8870670516f57ffb532a2819b755e287bcc96a960963502253c5f44a3ac70620a54c44d1986dd569caba1effcba440e2e5a88fcd1386ef02c76d16a1f79a5c6874197c8f01173b706135268c25e8afc6e2bda9f82d9475a4b3c4e55bdb240e692a5b368b289843bb2b6b7c9188861d0629e18a19694e3327d20be10480fd809b25048edb90294b513a0ded6e3667e45f6236fe3e937be817dee9f0937aab2637e911f85741a8cfba3f3ef41ce4baeab562dd452 := by decide +kernel
  have hden : bracketDen (focusAt (18 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x2fbdd7069094adb9b05d9a8b0bb4070f721869670378f4b0b1f0401dbfb56f5f43d1d74b27f3eefc133c0a524af1dd7c86a5e06ae24b4dd93417585352819db5dbd13c0b324eb5dffe4bdc4f29d0dcc5c8a496a4fa103889cb6bd3e3b9179a3350a6d37a67299364488ec98e911e948b3dc2989ad51d4b97a12ae51a2586233874d396903df11404aac8cccb075478469ce1526735c28abcab4bf9cce00f58170e8cb8526d74d053a0f5726ec6299d48f4157d205ea8f9ed0294d7ec26862f960d2c77a1ca94da0c8c515428cc57ec5fddab55bf272b3225520fcfd80fd46e03a47b8f227b10ef76c5461a21bdeac6c16f2069f3e170dd9540e88b5255a8870670516f57ffb532a2819b755e287bcc96a960963502253c5f44a3ac70620a54c44d1986dd569caba1effcba440e2e5a88fcd1386ef02c76d16a1f79a5c6874197c8f01173b706135268c25e8afc6e2bda9f82d9475a4b3c4e55bdb240e692a5b368b289843bb2b6b7c9188861d0629e18a19694e3327d20be10480fd809b25048edb90294b513a0ded6e3667e45f6236fe3e937be817dee9f0937aab2637e911f85741a8cfba3f3ef41ce4baeab562dd452 : ℤ) + 5 = 0x2fbdd7069094adb9b05d9a8b0bb4070f721869670378f4b0b1f0401dbfb56f5f43d1d74b27f3eefc133c0a524af1dd7c86a5e06ae24b4dd93417585352819db5dbd13c0b324eb5dffe4bdc4f29d0dcc5c8a496a4fa103889cb6bd3e3b9179a3350a6d37a67299364488ec98e911e948b3dc2989ad51d4b97a12ae51a2586233874d396903df11404aac8cccb075478469ce1526735c28abcab4bf9cce00f58170e8cb8526d74d053a0f5726ec6299d48f4157d205ea8f9ed0294d7ec26862f960d2c77a1ca94da0c8c515428cc57ec5fddab55bf272b3225520fcfd80fd46e03a47b8f227b10ef76c5461a21bdeac6c16f2069f3e170dd9540e88b5255a8870670516f57ffb532a2819b755e287bcc96a960963502253c5f44a3ac70620a54c44d1986dd569caba1effcba440e2e5a88fcd1386ef02c76d16a1f79a5c6874197c8f01173b706135268c25e8afc6e2bda9f82d9475a4b3c4e55bdb240e692a5b368b289843bb2b6b7c9188861d0629e18a19694e3327d20be10480fd809b25048edb90294b513a0ded6e3667e45f6236fe3e937be817dee9f0937aab2637e911f85741a8cfba3f3ef41ce4baeab562dd457 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0019 :
    betaHardy (catalogLo (18 : Fin 1000)) * betaHardy (catalogHi (18 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
