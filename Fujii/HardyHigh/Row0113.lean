import Fujii.HardyHigh.Row0113Part00
import Fujii.HardyHigh.Row0113Part01
import Fujii.HardyHigh.Row0113Part02
import Fujii.HardyHigh.Row0113Part03
import Fujii.HardyHigh.Row0113Part04
import Fujii.HardyHigh.Row0113Part05
import Fujii.HardyHigh.Row0113Part06
import Fujii.HardyHigh.Row0113Part07
import Fujii.HardyHigh.Row0113Part08
import Fujii.HardyHigh.Row0113Part09
import Fujii.HardyHigh.Row0113Part10
import Fujii.HardyHigh.Row0113Part11
import Fujii.HardyHigh.Row0113Part12
import Fujii.HardyHigh.Row0113Part13
import Fujii.HardyHigh.Row0113Part14
import Fujii.HardyHigh.Row0113Part15
import Fujii.HardyHigh.Row0113Part16
import Fujii.HardyHigh.Row0113Part17
import Fujii.HardyHigh.Row0113Part18
import Fujii.HardyHigh.Row0113Part19
import Fujii.HardyHigh.Row0113Part20
import Fujii.HardyHigh.Row0113Part21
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
  ⟨highNodesPart00, Row0113Part00.lo⟩,
  ⟨highNodesPart01, Row0113Part01.lo⟩,
  ⟨highNodesPart02, Row0113Part02.lo⟩,
  ⟨highNodesPart03, Row0113Part03.lo⟩,
  ⟨highNodesPart04, Row0113Part04.lo⟩,
  ⟨highNodesPart05, Row0113Part05.lo⟩,
  ⟨highNodesPart06, Row0113Part06.lo⟩,
  ⟨highNodesPart07, Row0113Part07.lo⟩,
  ⟨highNodesPart08, Row0113Part08.lo⟩,
  ⟨highNodesPart09, Row0113Part09.lo⟩,
  ⟨highNodesPart10, Row0113Part10.lo⟩,
  ⟨highNodesPart11, Row0113Part11.lo⟩,
  ⟨highNodesPart12, Row0113Part12.lo⟩,
  ⟨highNodesPart13, Row0113Part13.lo⟩,
  ⟨highNodesPart14, Row0113Part14.lo⟩,
  ⟨highNodesPart15, Row0113Part15.lo⟩,
  ⟨highNodesPart16, Row0113Part16.lo⟩,
  ⟨highNodesPart17, Row0113Part17.lo⟩,
  ⟨highNodesPart18, Row0113Part18.lo⟩,
  ⟨highNodesPart19, Row0113Part19.lo⟩,
  ⟨highNodesPart20, Row0113Part20.lo⟩,
  ⟨highNodesPart21, Row0113Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xbb119a4b48493fe01754b9b9ecf44aeb0d8df21b8ac57ec8820b8faa94491960a77a4ac9d15ba793dac0aaa15dce5534fbb56b9dbfaccae83f4642430a4db952ef1bd6cf10937d14e16dcd15a2a21e78006a3473a88a3b1aeea0bed9764393fffd6ac20b106029fca01f51ecf9c36f0d04325b296df2b65969f24d231773199eb3632cd22f99011424ad3679201bfd28de44cf22805e76f8bde2ea74526090fcf9a0d7f1ec9d2705931bdfa0c3552d000650ca551706edc844c04778ac7ea02e0f9a956515ea558fe924c20a9bb5e3a1c139b36979ac89cc82df1bfeae8f20c9b4032c574646f29282b2f30a7096c7b94eaa7be2e3989229a34b399ae04374682f7b2b8783eb8babf9753781e7604cb03bb7dd7f8371081726b2e70f9a20794343b1ab71366898fffcc0c9c10b7378d53dd6f0a1c95250b63b605a549ed59b32c98497a7dd11311006492a15903f2377ce5b99317af126485defc4970814025770ae7bd8de13c1adb6d0c45553daaec8485d49563385839bd462500b345e551e3afff97f0ebb13748ec190bfbfffafbfd714e2b9c658c7b8573928164c525de33b4950da77e2f155b0363f54fbeae6e4f9 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0113Part00.lo_sum,
    Row0113Part01.lo_sum,
    Row0113Part02.lo_sum,
    Row0113Part03.lo_sum,
    Row0113Part04.lo_sum,
    Row0113Part05.lo_sum,
    Row0113Part06.lo_sum,
    Row0113Part07.lo_sum,
    Row0113Part08.lo_sum,
    Row0113Part09.lo_sum,
    Row0113Part10.lo_sum,
    Row0113Part11.lo_sum,
    Row0113Part12.lo_sum,
    Row0113Part13.lo_sum,
    Row0113Part14.lo_sum,
    Row0113Part15.lo_sum,
    Row0113Part16.lo_sum,
    Row0113Part17.lo_sum,
    Row0113Part18.lo_sum,
    Row0113Part19.lo_sum,
    Row0113Part20.lo_sum,
    Row0113Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0113Part00.hi⟩,
  ⟨highNodesPart01, Row0113Part01.hi⟩,
  ⟨highNodesPart02, Row0113Part02.hi⟩,
  ⟨highNodesPart03, Row0113Part03.hi⟩,
  ⟨highNodesPart04, Row0113Part04.hi⟩,
  ⟨highNodesPart05, Row0113Part05.hi⟩,
  ⟨highNodesPart06, Row0113Part06.hi⟩,
  ⟨highNodesPart07, Row0113Part07.hi⟩,
  ⟨highNodesPart08, Row0113Part08.hi⟩,
  ⟨highNodesPart09, Row0113Part09.hi⟩,
  ⟨highNodesPart10, Row0113Part10.hi⟩,
  ⟨highNodesPart11, Row0113Part11.hi⟩,
  ⟨highNodesPart12, Row0113Part12.hi⟩,
  ⟨highNodesPart13, Row0113Part13.hi⟩,
  ⟨highNodesPart14, Row0113Part14.hi⟩,
  ⟨highNodesPart15, Row0113Part15.hi⟩,
  ⟨highNodesPart16, Row0113Part16.hi⟩,
  ⟨highNodesPart17, Row0113Part17.hi⟩,
  ⟨highNodesPart18, Row0113Part18.hi⟩,
  ⟨highNodesPart19, Row0113Part19.hi⟩,
  ⟨highNodesPart20, Row0113Part20.hi⟩,
  ⟨highNodesPart21, Row0113Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xbb119a4b48493fe01754b9b9ecf44aeb0d8df21b8ac57ec8820b8faa94491960a77a4ac9d15ba793dac0aaa15dce5534fbb56b9dbfaccae83f4642430a4db952ef1bd6cf10937d14e16dcd15a2a21e78006a3473a88a3b1aeea0bed9764393fffd6ac20b106029fca01f51ecf9c36f0d04325b296df2b65969f24d231773199eb3632cd22f99011424ad3679201bfd28de44cf22805e76f8bde2ea74526090fcf9a0d7f1ec9d2705931bdfa0c3552d000650ca551706edc844c04778ac7ea02e0f9a956515ea558fe924c20a9bb5e3a1c139b36979ac89cc82df1bfeae8f20c9b4032c574646f29282b2f30a7096c7b94eaa7be2e3989229a34b399ae04374682f7b2b8783eb8babf9753781e7604cb03bb7dd7f8371081726b2e70f9a20794343b1ab71366898fffcc0c9c10b7378d53dd6f0a1c95250b63b605a549ed59b32c98497a7dd11311006492a15903f2377ce5b99317af126485defc4970814025770ae7bd8de13c1adb6d0c45553daaec8485d49563385839bd462500b345e551e3afff97f0ebb13748ec190bfbfffafbfd714e2b9c658c7b8573928164c525de33b4950da77e2f155b0363f54fbeae6e4fe (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0113Part00.hi_sum,
    Row0113Part01.hi_sum,
    Row0113Part02.hi_sum,
    Row0113Part03.hi_sum,
    Row0113Part04.hi_sum,
    Row0113Part05.hi_sum,
    Row0113Part06.hi_sum,
    Row0113Part07.hi_sum,
    Row0113Part08.hi_sum,
    Row0113Part09.hi_sum,
    Row0113Part10.hi_sum,
    Row0113Part11.hi_sum,
    Row0113Part12.hi_sum,
    Row0113Part13.hi_sum,
    Row0113Part14.hi_sum,
    Row0113Part15.hi_sum,
    Row0113Part16.hi_sum,
    Row0113Part17.hi_sum,
    Row0113Part18.hi_sum,
    Row0113Part19.hi_sum,
    Row0113Part20.hi_sum,
    Row0113Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (112 : Fin 1000) = true := by
  have hlo : (rowAt (112 : Fin 1000).val).lo = 0xbb119a4b48493fe01754b9b9ecf44aeb0d8df21b8ac57ec8820b8faa94491960a77a4ac9d15ba793dac0aaa15dce5534fbb56b9dbfaccae83f4642430a4db952ef1bd6cf10937d14e16dcd15a2a21e78006a3473a88a3b1aeea0bed9764393fffd6ac20b106029fca01f51ecf9c36f0d04325b296df2b65969f24d231773199eb3632cd22f99011424ad3679201bfd28de44cf22805e76f8bde2ea74526090fcf9a0d7f1ec9d2705931bdfa0c3552d000650ca551706edc844c04778ac7ea02e0f9a956515ea558fe924c20a9bb5e3a1c139b36979ac89cc82df1bfeae8f20c9b4032c574646f29282b2f30a7096c7b94eaa7be2e3989229a34b399ae04374682f7b2b8783eb8babf9753781e7604cb03bb7dd7f8371081726b2e70f9a20794343b1ab71366898fffcc0c9c10b7378d53dd6f0a1c95250b63b605a549ed59b32c98497a7dd11311006492a15903f2377ce5b99317af126485defc4970814025770ae7bd8de13c1adb6d0c45553daaec8485d49563385839bd462500b345e551e3afff97f0ebb13748ec190bfbfffafbfd714e2b9c658c7b8573928164c525de33b4950da77e2f155b0363f54fbeae6e4f9 := by decide +kernel
  have hden : bracketDen (focusAt (112 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xbb119a4b48493fe01754b9b9ecf44aeb0d8df21b8ac57ec8820b8faa94491960a77a4ac9d15ba793dac0aaa15dce5534fbb56b9dbfaccae83f4642430a4db952ef1bd6cf10937d14e16dcd15a2a21e78006a3473a88a3b1aeea0bed9764393fffd6ac20b106029fca01f51ecf9c36f0d04325b296df2b65969f24d231773199eb3632cd22f99011424ad3679201bfd28de44cf22805e76f8bde2ea74526090fcf9a0d7f1ec9d2705931bdfa0c3552d000650ca551706edc844c04778ac7ea02e0f9a956515ea558fe924c20a9bb5e3a1c139b36979ac89cc82df1bfeae8f20c9b4032c574646f29282b2f30a7096c7b94eaa7be2e3989229a34b399ae04374682f7b2b8783eb8babf9753781e7604cb03bb7dd7f8371081726b2e70f9a20794343b1ab71366898fffcc0c9c10b7378d53dd6f0a1c95250b63b605a549ed59b32c98497a7dd11311006492a15903f2377ce5b99317af126485defc4970814025770ae7bd8de13c1adb6d0c45553daaec8485d49563385839bd462500b345e551e3afff97f0ebb13748ec190bfbfffafbfd714e2b9c658c7b8573928164c525de33b4950da77e2f155b0363f54fbeae6e4f9 : ℤ) + 5 = 0xbb119a4b48493fe01754b9b9ecf44aeb0d8df21b8ac57ec8820b8faa94491960a77a4ac9d15ba793dac0aaa15dce5534fbb56b9dbfaccae83f4642430a4db952ef1bd6cf10937d14e16dcd15a2a21e78006a3473a88a3b1aeea0bed9764393fffd6ac20b106029fca01f51ecf9c36f0d04325b296df2b65969f24d231773199eb3632cd22f99011424ad3679201bfd28de44cf22805e76f8bde2ea74526090fcf9a0d7f1ec9d2705931bdfa0c3552d000650ca551706edc844c04778ac7ea02e0f9a956515ea558fe924c20a9bb5e3a1c139b36979ac89cc82df1bfeae8f20c9b4032c574646f29282b2f30a7096c7b94eaa7be2e3989229a34b399ae04374682f7b2b8783eb8babf9753781e7604cb03bb7dd7f8371081726b2e70f9a20794343b1ab71366898fffcc0c9c10b7378d53dd6f0a1c95250b63b605a549ed59b32c98497a7dd11311006492a15903f2377ce5b99317af126485defc4970814025770ae7bd8de13c1adb6d0c45553daaec8485d49563385839bd462500b345e551e3afff97f0ebb13748ec190bfbfffafbfd714e2b9c658c7b8573928164c525de33b4950da77e2f155b0363f54fbeae6e4fe by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0113 :
    betaHardy (catalogLo (112 : Fin 1000)) * betaHardy (catalogHi (112 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
