import Fujii.HardyHigh.Row0064Part00
import Fujii.HardyHigh.Row0064Part01
import Fujii.HardyHigh.Row0064Part02
import Fujii.HardyHigh.Row0064Part03
import Fujii.HardyHigh.Row0064Part04
import Fujii.HardyHigh.Row0064Part05
import Fujii.HardyHigh.Row0064Part06
import Fujii.HardyHigh.Row0064Part07
import Fujii.HardyHigh.Row0064Part08
import Fujii.HardyHigh.Row0064Part09
import Fujii.HardyHigh.Row0064Part10
import Fujii.HardyHigh.Row0064Part11
import Fujii.HardyHigh.Row0064Part12
import Fujii.HardyHigh.Row0064Part13
import Fujii.HardyHigh.Row0064Part14
import Fujii.HardyHigh.Row0064Part15
import Fujii.HardyHigh.Row0064Part16
import Fujii.HardyHigh.Row0064Part17
import Fujii.HardyHigh.Row0064Part18
import Fujii.HardyHigh.Row0064Part19
import Fujii.HardyHigh.Row0064Part20
import Fujii.HardyHigh.Row0064Part21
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
  ⟨highNodesPart00, Row0064Part00.lo⟩,
  ⟨highNodesPart01, Row0064Part01.lo⟩,
  ⟨highNodesPart02, Row0064Part02.lo⟩,
  ⟨highNodesPart03, Row0064Part03.lo⟩,
  ⟨highNodesPart04, Row0064Part04.lo⟩,
  ⟨highNodesPart05, Row0064Part05.lo⟩,
  ⟨highNodesPart06, Row0064Part06.lo⟩,
  ⟨highNodesPart07, Row0064Part07.lo⟩,
  ⟨highNodesPart08, Row0064Part08.lo⟩,
  ⟨highNodesPart09, Row0064Part09.lo⟩,
  ⟨highNodesPart10, Row0064Part10.lo⟩,
  ⟨highNodesPart11, Row0064Part11.lo⟩,
  ⟨highNodesPart12, Row0064Part12.lo⟩,
  ⟨highNodesPart13, Row0064Part13.lo⟩,
  ⟨highNodesPart14, Row0064Part14.lo⟩,
  ⟨highNodesPart15, Row0064Part15.lo⟩,
  ⟨highNodesPart16, Row0064Part16.lo⟩,
  ⟨highNodesPart17, Row0064Part17.lo⟩,
  ⟨highNodesPart18, Row0064Part18.lo⟩,
  ⟨highNodesPart19, Row0064Part19.lo⟩,
  ⟨highNodesPart20, Row0064Part20.lo⟩,
  ⟨highNodesPart21, Row0064Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x7773f724ffbcb4a72d50b8e78dacdd97b260a241d6c98bf2f2c7359e08cce8f7eabffabe74222b95f21e7634cd1267364439b440b7835558d9a1061d2341a9c067e3786881f98eed6630301a88a3d8094729eafe1615ad8059067c5d1d7e6d306f7652cc7aa60957889e8e587e1e58358a7ea58d2578c7d4e997874716c34be9aef0f55c605933ee2956e688f2d27dd2b778e1a92d7297979ecf89f524bbe80127fa46aae97ea021760f63071b75be4c711162112277a51454e19999b94072c53b28eced690f33bd71a424c79ffd236e1d7282c7334d41e301cf385a3adcc238e9b939da68da7422df5767b5748744aa4e45b77d7affff941e4baeff37477ea7fbfc9027cc8e5df918d36cecc48317a32a29da93f36a46783efc1881c8c82797e34b6889e4c01d4e6e8899b481a3df39dccab28478a6c94eee64749c3c120f19624c81d70a64d414a71adc78af0757080ece39aed1e0e2dcd79751b657f78594842c12cab99a4faa96f12c261269bde62ef306278bd399eb1942c2565f0a119e11243d019c94acd5dbcff6cba37f5ef91f3e9411462db7ebc28d8a7780841c211287549834ea382fe95cab17826a2cac76 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0064Part00.lo_sum,
    Row0064Part01.lo_sum,
    Row0064Part02.lo_sum,
    Row0064Part03.lo_sum,
    Row0064Part04.lo_sum,
    Row0064Part05.lo_sum,
    Row0064Part06.lo_sum,
    Row0064Part07.lo_sum,
    Row0064Part08.lo_sum,
    Row0064Part09.lo_sum,
    Row0064Part10.lo_sum,
    Row0064Part11.lo_sum,
    Row0064Part12.lo_sum,
    Row0064Part13.lo_sum,
    Row0064Part14.lo_sum,
    Row0064Part15.lo_sum,
    Row0064Part16.lo_sum,
    Row0064Part17.lo_sum,
    Row0064Part18.lo_sum,
    Row0064Part19.lo_sum,
    Row0064Part20.lo_sum,
    Row0064Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0064Part00.hi⟩,
  ⟨highNodesPart01, Row0064Part01.hi⟩,
  ⟨highNodesPart02, Row0064Part02.hi⟩,
  ⟨highNodesPart03, Row0064Part03.hi⟩,
  ⟨highNodesPart04, Row0064Part04.hi⟩,
  ⟨highNodesPart05, Row0064Part05.hi⟩,
  ⟨highNodesPart06, Row0064Part06.hi⟩,
  ⟨highNodesPart07, Row0064Part07.hi⟩,
  ⟨highNodesPart08, Row0064Part08.hi⟩,
  ⟨highNodesPart09, Row0064Part09.hi⟩,
  ⟨highNodesPart10, Row0064Part10.hi⟩,
  ⟨highNodesPart11, Row0064Part11.hi⟩,
  ⟨highNodesPart12, Row0064Part12.hi⟩,
  ⟨highNodesPart13, Row0064Part13.hi⟩,
  ⟨highNodesPart14, Row0064Part14.hi⟩,
  ⟨highNodesPart15, Row0064Part15.hi⟩,
  ⟨highNodesPart16, Row0064Part16.hi⟩,
  ⟨highNodesPart17, Row0064Part17.hi⟩,
  ⟨highNodesPart18, Row0064Part18.hi⟩,
  ⟨highNodesPart19, Row0064Part19.hi⟩,
  ⟨highNodesPart20, Row0064Part20.hi⟩,
  ⟨highNodesPart21, Row0064Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x7773f724ffbcb4a72d50b8e78dacdd97b260a241d6c98bf2f2c7359e08cce8f7eabffabe74222b95f21e7634cd1267364439b440b7835558d9a1061d2341a9c067e3786881f98eed6630301a88a3d8094729eafe1615ad8059067c5d1d7e6d306f7652cc7aa60957889e8e587e1e58358a7ea58d2578c7d4e997874716c34be9aef0f55c605933ee2956e688f2d27dd2b778e1a92d7297979ecf89f524bbe80127fa46aae97ea021760f63071b75be4c711162112277a51454e19999b94072c53b28eced690f33bd71a424c79ffd236e1d7282c7334d41e301cf385a3adcc238e9b939da68da7422df5767b5748744aa4e45b77d7affff941e4baeff37477ea7fbfc9027cc8e5df918d36cecc48317a32a29da93f36a46783efc1881c8c82797e34b6889e4c01d4e6e8899b481a3df39dccab28478a6c94eee64749c3c120f19624c81d70a64d414a71adc78af0757080ece39aed1e0e2dcd79751b657f78594842c12cab99a4faa96f12c261269bde62ef306278bd399eb1942c2565f0a119e11243d019c94acd5dbcff6cba37f5ef91f3e9411462db7ebc28d8a7780841c211287549834ea382fe95cab17826a2cac7b (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0064Part00.hi_sum,
    Row0064Part01.hi_sum,
    Row0064Part02.hi_sum,
    Row0064Part03.hi_sum,
    Row0064Part04.hi_sum,
    Row0064Part05.hi_sum,
    Row0064Part06.hi_sum,
    Row0064Part07.hi_sum,
    Row0064Part08.hi_sum,
    Row0064Part09.hi_sum,
    Row0064Part10.hi_sum,
    Row0064Part11.hi_sum,
    Row0064Part12.hi_sum,
    Row0064Part13.hi_sum,
    Row0064Part14.hi_sum,
    Row0064Part15.hi_sum,
    Row0064Part16.hi_sum,
    Row0064Part17.hi_sum,
    Row0064Part18.hi_sum,
    Row0064Part19.hi_sum,
    Row0064Part20.hi_sum,
    Row0064Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (63 : Fin 1000) = true := by
  have hlo : (rowAt (63 : Fin 1000).val).lo = 0x7773f724ffbcb4a72d50b8e78dacdd97b260a241d6c98bf2f2c7359e08cce8f7eabffabe74222b95f21e7634cd1267364439b440b7835558d9a1061d2341a9c067e3786881f98eed6630301a88a3d8094729eafe1615ad8059067c5d1d7e6d306f7652cc7aa60957889e8e587e1e58358a7ea58d2578c7d4e997874716c34be9aef0f55c605933ee2956e688f2d27dd2b778e1a92d7297979ecf89f524bbe80127fa46aae97ea021760f63071b75be4c711162112277a51454e19999b94072c53b28eced690f33bd71a424c79ffd236e1d7282c7334d41e301cf385a3adcc238e9b939da68da7422df5767b5748744aa4e45b77d7affff941e4baeff37477ea7fbfc9027cc8e5df918d36cecc48317a32a29da93f36a46783efc1881c8c82797e34b6889e4c01d4e6e8899b481a3df39dccab28478a6c94eee64749c3c120f19624c81d70a64d414a71adc78af0757080ece39aed1e0e2dcd79751b657f78594842c12cab99a4faa96f12c261269bde62ef306278bd399eb1942c2565f0a119e11243d019c94acd5dbcff6cba37f5ef91f3e9411462db7ebc28d8a7780841c211287549834ea382fe95cab17826a2cac76 := by decide +kernel
  have hden : bracketDen (focusAt (63 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x7773f724ffbcb4a72d50b8e78dacdd97b260a241d6c98bf2f2c7359e08cce8f7eabffabe74222b95f21e7634cd1267364439b440b7835558d9a1061d2341a9c067e3786881f98eed6630301a88a3d8094729eafe1615ad8059067c5d1d7e6d306f7652cc7aa60957889e8e587e1e58358a7ea58d2578c7d4e997874716c34be9aef0f55c605933ee2956e688f2d27dd2b778e1a92d7297979ecf89f524bbe80127fa46aae97ea021760f63071b75be4c711162112277a51454e19999b94072c53b28eced690f33bd71a424c79ffd236e1d7282c7334d41e301cf385a3adcc238e9b939da68da7422df5767b5748744aa4e45b77d7affff941e4baeff37477ea7fbfc9027cc8e5df918d36cecc48317a32a29da93f36a46783efc1881c8c82797e34b6889e4c01d4e6e8899b481a3df39dccab28478a6c94eee64749c3c120f19624c81d70a64d414a71adc78af0757080ece39aed1e0e2dcd79751b657f78594842c12cab99a4faa96f12c261269bde62ef306278bd399eb1942c2565f0a119e11243d019c94acd5dbcff6cba37f5ef91f3e9411462db7ebc28d8a7780841c211287549834ea382fe95cab17826a2cac76 : ℤ) + 5 = 0x7773f724ffbcb4a72d50b8e78dacdd97b260a241d6c98bf2f2c7359e08cce8f7eabffabe74222b95f21e7634cd1267364439b440b7835558d9a1061d2341a9c067e3786881f98eed6630301a88a3d8094729eafe1615ad8059067c5d1d7e6d306f7652cc7aa60957889e8e587e1e58358a7ea58d2578c7d4e997874716c34be9aef0f55c605933ee2956e688f2d27dd2b778e1a92d7297979ecf89f524bbe80127fa46aae97ea021760f63071b75be4c711162112277a51454e19999b94072c53b28eced690f33bd71a424c79ffd236e1d7282c7334d41e301cf385a3adcc238e9b939da68da7422df5767b5748744aa4e45b77d7affff941e4baeff37477ea7fbfc9027cc8e5df918d36cecc48317a32a29da93f36a46783efc1881c8c82797e34b6889e4c01d4e6e8899b481a3df39dccab28478a6c94eee64749c3c120f19624c81d70a64d414a71adc78af0757080ece39aed1e0e2dcd79751b657f78594842c12cab99a4faa96f12c261269bde62ef306278bd399eb1942c2565f0a119e11243d019c94acd5dbcff6cba37f5ef91f3e9411462db7ebc28d8a7780841c211287549834ea382fe95cab17826a2cac7b by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0064 :
    betaHardy (catalogLo (63 : Fin 1000)) * betaHardy (catalogHi (63 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
