import Fujii.HardyHigh.Row0007Part00
import Fujii.HardyHigh.Row0007Part01
import Fujii.HardyHigh.Row0007Part02
import Fujii.HardyHigh.Row0007Part03
import Fujii.HardyHigh.Row0007Part04
import Fujii.HardyHigh.Row0007Part05
import Fujii.HardyHigh.Row0007Part06
import Fujii.HardyHigh.Row0007Part07
import Fujii.HardyHigh.Row0007Part08
import Fujii.HardyHigh.Row0007Part09
import Fujii.HardyHigh.Row0007Part10
import Fujii.HardyHigh.Row0007Part11
import Fujii.HardyHigh.Row0007Part12
import Fujii.HardyHigh.Row0007Part13
import Fujii.HardyHigh.Row0007Part14
import Fujii.HardyHigh.Row0007Part15
import Fujii.HardyHigh.Row0007Part16
import Fujii.HardyHigh.Row0007Part17
import Fujii.HardyHigh.Row0007Part18
import Fujii.HardyHigh.Row0007Part19
import Fujii.HardyHigh.Row0007Part20
import Fujii.HardyHigh.Row0007Part21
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
  ⟨highNodesPart00, Row0007Part00.lo⟩,
  ⟨highNodesPart01, Row0007Part01.lo⟩,
  ⟨highNodesPart02, Row0007Part02.lo⟩,
  ⟨highNodesPart03, Row0007Part03.lo⟩,
  ⟨highNodesPart04, Row0007Part04.lo⟩,
  ⟨highNodesPart05, Row0007Part05.lo⟩,
  ⟨highNodesPart06, Row0007Part06.lo⟩,
  ⟨highNodesPart07, Row0007Part07.lo⟩,
  ⟨highNodesPart08, Row0007Part08.lo⟩,
  ⟨highNodesPart09, Row0007Part09.lo⟩,
  ⟨highNodesPart10, Row0007Part10.lo⟩,
  ⟨highNodesPart11, Row0007Part11.lo⟩,
  ⟨highNodesPart12, Row0007Part12.lo⟩,
  ⟨highNodesPart13, Row0007Part13.lo⟩,
  ⟨highNodesPart14, Row0007Part14.lo⟩,
  ⟨highNodesPart15, Row0007Part15.lo⟩,
  ⟨highNodesPart16, Row0007Part16.lo⟩,
  ⟨highNodesPart17, Row0007Part17.lo⟩,
  ⟨highNodesPart18, Row0007Part18.lo⟩,
  ⟨highNodesPart19, Row0007Part19.lo⟩,
  ⟨highNodesPart20, Row0007Part20.lo⟩,
  ⟨highNodesPart21, Row0007Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x174743af0359141766e5c7920809076bff230b6f028117fb4a2a7924bcaaec5795dd22e457ca4847b23eee508672d40e41461da8cf4723d8c1f4932c5290885526749e565e96873352feed46677a8048c1c991c511d44ca4712a5986b02986a4190f69bdc039d335bfbf36eb90d81c8e12b8b820c4549cc06f29b79c817d5c6e742e8f9594b7d7bf57c97885f45dea3a79147c058f5cd678a21369f6a558b370cfcc6453bef2e3b4b75cec67c606f7123826f8fdd7e0009cfbde27a5da5b028d22a56cd2e314bd1f670ac3d7bbded7323e567086b8896d02453964cba2a4c054ed4a8bdf68eb50dc0d7f5182aa4b8e2ceb98e68745bbad9e3432610a98815cc7753f92f4846bdfb53dcfcac7bad9a4ebb1c25263ac46a5bc1594f34cafc63bb42a3f3535cf4a7c989d7fe6952422cace3483ce3e5068d1c6fd0d25f7170dfb920fa9afd81be3b5425914b05d97788c220acda620978411ee829adb0c01dc8294d6544478f9872f0a43d0e761ecceb4500d8177486129ef03beacd595f588234b884da1ff10736a62608e9a45772a97195106dfe2855e3be8af097a4f803fb2e08104c17762e360284a8ad49c9a576a08d2 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0007Part00.lo_sum,
    Row0007Part01.lo_sum,
    Row0007Part02.lo_sum,
    Row0007Part03.lo_sum,
    Row0007Part04.lo_sum,
    Row0007Part05.lo_sum,
    Row0007Part06.lo_sum,
    Row0007Part07.lo_sum,
    Row0007Part08.lo_sum,
    Row0007Part09.lo_sum,
    Row0007Part10.lo_sum,
    Row0007Part11.lo_sum,
    Row0007Part12.lo_sum,
    Row0007Part13.lo_sum,
    Row0007Part14.lo_sum,
    Row0007Part15.lo_sum,
    Row0007Part16.lo_sum,
    Row0007Part17.lo_sum,
    Row0007Part18.lo_sum,
    Row0007Part19.lo_sum,
    Row0007Part20.lo_sum,
    Row0007Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0007Part00.hi⟩,
  ⟨highNodesPart01, Row0007Part01.hi⟩,
  ⟨highNodesPart02, Row0007Part02.hi⟩,
  ⟨highNodesPart03, Row0007Part03.hi⟩,
  ⟨highNodesPart04, Row0007Part04.hi⟩,
  ⟨highNodesPart05, Row0007Part05.hi⟩,
  ⟨highNodesPart06, Row0007Part06.hi⟩,
  ⟨highNodesPart07, Row0007Part07.hi⟩,
  ⟨highNodesPart08, Row0007Part08.hi⟩,
  ⟨highNodesPart09, Row0007Part09.hi⟩,
  ⟨highNodesPart10, Row0007Part10.hi⟩,
  ⟨highNodesPart11, Row0007Part11.hi⟩,
  ⟨highNodesPart12, Row0007Part12.hi⟩,
  ⟨highNodesPart13, Row0007Part13.hi⟩,
  ⟨highNodesPart14, Row0007Part14.hi⟩,
  ⟨highNodesPart15, Row0007Part15.hi⟩,
  ⟨highNodesPart16, Row0007Part16.hi⟩,
  ⟨highNodesPart17, Row0007Part17.hi⟩,
  ⟨highNodesPart18, Row0007Part18.hi⟩,
  ⟨highNodesPart19, Row0007Part19.hi⟩,
  ⟨highNodesPart20, Row0007Part20.hi⟩,
  ⟨highNodesPart21, Row0007Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x174743af0359141766e5c7920809076bff230b6f028117fb4a2a7924bcaaec5795dd22e457ca4847b23eee508672d40e41461da8cf4723d8c1f4932c5290885526749e565e96873352feed46677a8048c1c991c511d44ca4712a5986b02986a4190f69bdc039d335bfbf36eb90d81c8e12b8b820c4549cc06f29b79c817d5c6e742e8f9594b7d7bf57c97885f45dea3a79147c058f5cd678a21369f6a558b370cfcc6453bef2e3b4b75cec67c606f7123826f8fdd7e0009cfbde27a5da5b028d22a56cd2e314bd1f670ac3d7bbded7323e567086b8896d02453964cba2a4c054ed4a8bdf68eb50dc0d7f5182aa4b8e2ceb98e68745bbad9e3432610a98815cc7753f92f4846bdfb53dcfcac7bad9a4ebb1c25263ac46a5bc1594f34cafc63bb42a3f3535cf4a7c989d7fe6952422cace3483ce3e5068d1c6fd0d25f7170dfb920fa9afd81be3b5425914b05d97788c220acda620978411ee829adb0c01dc8294d6544478f9872f0a43d0e761ecceb4500d8177486129ef03beacd595f588234b884da1ff10736a62608e9a45772a97195106dfe2855e3be8af097a4f803fb2e08104c17762e360284a8ad49c9a576a08d7 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0007Part00.hi_sum,
    Row0007Part01.hi_sum,
    Row0007Part02.hi_sum,
    Row0007Part03.hi_sum,
    Row0007Part04.hi_sum,
    Row0007Part05.hi_sum,
    Row0007Part06.hi_sum,
    Row0007Part07.hi_sum,
    Row0007Part08.hi_sum,
    Row0007Part09.hi_sum,
    Row0007Part10.hi_sum,
    Row0007Part11.hi_sum,
    Row0007Part12.hi_sum,
    Row0007Part13.hi_sum,
    Row0007Part14.hi_sum,
    Row0007Part15.hi_sum,
    Row0007Part16.hi_sum,
    Row0007Part17.hi_sum,
    Row0007Part18.hi_sum,
    Row0007Part19.hi_sum,
    Row0007Part20.hi_sum,
    Row0007Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (6 : Fin 1000) = true := by
  have hlo : (rowAt (6 : Fin 1000).val).lo = 0x174743af0359141766e5c7920809076bff230b6f028117fb4a2a7924bcaaec5795dd22e457ca4847b23eee508672d40e41461da8cf4723d8c1f4932c5290885526749e565e96873352feed46677a8048c1c991c511d44ca4712a5986b02986a4190f69bdc039d335bfbf36eb90d81c8e12b8b820c4549cc06f29b79c817d5c6e742e8f9594b7d7bf57c97885f45dea3a79147c058f5cd678a21369f6a558b370cfcc6453bef2e3b4b75cec67c606f7123826f8fdd7e0009cfbde27a5da5b028d22a56cd2e314bd1f670ac3d7bbded7323e567086b8896d02453964cba2a4c054ed4a8bdf68eb50dc0d7f5182aa4b8e2ceb98e68745bbad9e3432610a98815cc7753f92f4846bdfb53dcfcac7bad9a4ebb1c25263ac46a5bc1594f34cafc63bb42a3f3535cf4a7c989d7fe6952422cace3483ce3e5068d1c6fd0d25f7170dfb920fa9afd81be3b5425914b05d97788c220acda620978411ee829adb0c01dc8294d6544478f9872f0a43d0e761ecceb4500d8177486129ef03beacd595f588234b884da1ff10736a62608e9a45772a97195106dfe2855e3be8af097a4f803fb2e08104c17762e360284a8ad49c9a576a08d2 := by decide +kernel
  have hden : bracketDen (focusAt (6 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x174743af0359141766e5c7920809076bff230b6f028117fb4a2a7924bcaaec5795dd22e457ca4847b23eee508672d40e41461da8cf4723d8c1f4932c5290885526749e565e96873352feed46677a8048c1c991c511d44ca4712a5986b02986a4190f69bdc039d335bfbf36eb90d81c8e12b8b820c4549cc06f29b79c817d5c6e742e8f9594b7d7bf57c97885f45dea3a79147c058f5cd678a21369f6a558b370cfcc6453bef2e3b4b75cec67c606f7123826f8fdd7e0009cfbde27a5da5b028d22a56cd2e314bd1f670ac3d7bbded7323e567086b8896d02453964cba2a4c054ed4a8bdf68eb50dc0d7f5182aa4b8e2ceb98e68745bbad9e3432610a98815cc7753f92f4846bdfb53dcfcac7bad9a4ebb1c25263ac46a5bc1594f34cafc63bb42a3f3535cf4a7c989d7fe6952422cace3483ce3e5068d1c6fd0d25f7170dfb920fa9afd81be3b5425914b05d97788c220acda620978411ee829adb0c01dc8294d6544478f9872f0a43d0e761ecceb4500d8177486129ef03beacd595f588234b884da1ff10736a62608e9a45772a97195106dfe2855e3be8af097a4f803fb2e08104c17762e360284a8ad49c9a576a08d2 : ℤ) + 5 = 0x174743af0359141766e5c7920809076bff230b6f028117fb4a2a7924bcaaec5795dd22e457ca4847b23eee508672d40e41461da8cf4723d8c1f4932c5290885526749e565e96873352feed46677a8048c1c991c511d44ca4712a5986b02986a4190f69bdc039d335bfbf36eb90d81c8e12b8b820c4549cc06f29b79c817d5c6e742e8f9594b7d7bf57c97885f45dea3a79147c058f5cd678a21369f6a558b370cfcc6453bef2e3b4b75cec67c606f7123826f8fdd7e0009cfbde27a5da5b028d22a56cd2e314bd1f670ac3d7bbded7323e567086b8896d02453964cba2a4c054ed4a8bdf68eb50dc0d7f5182aa4b8e2ceb98e68745bbad9e3432610a98815cc7753f92f4846bdfb53dcfcac7bad9a4ebb1c25263ac46a5bc1594f34cafc63bb42a3f3535cf4a7c989d7fe6952422cace3483ce3e5068d1c6fd0d25f7170dfb920fa9afd81be3b5425914b05d97788c220acda620978411ee829adb0c01dc8294d6544478f9872f0a43d0e761ecceb4500d8177486129ef03beacd595f588234b884da1ff10736a62608e9a45772a97195106dfe2855e3be8af097a4f803fb2e08104c17762e360284a8ad49c9a576a08d7 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0007 :
    betaHardy (catalogLo (6 : Fin 1000)) * betaHardy (catalogHi (6 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
