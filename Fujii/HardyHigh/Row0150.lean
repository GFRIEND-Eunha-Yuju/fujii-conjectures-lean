import Fujii.HardyHigh.Row0150Part00
import Fujii.HardyHigh.Row0150Part01
import Fujii.HardyHigh.Row0150Part02
import Fujii.HardyHigh.Row0150Part03
import Fujii.HardyHigh.Row0150Part04
import Fujii.HardyHigh.Row0150Part05
import Fujii.HardyHigh.Row0150Part06
import Fujii.HardyHigh.Row0150Part07
import Fujii.HardyHigh.Row0150Part08
import Fujii.HardyHigh.Row0150Part09
import Fujii.HardyHigh.Row0150Part10
import Fujii.HardyHigh.Row0150Part11
import Fujii.HardyHigh.Row0150Part12
import Fujii.HardyHigh.Row0150Part13
import Fujii.HardyHigh.Row0150Part14
import Fujii.HardyHigh.Row0150Part15
import Fujii.HardyHigh.Row0150Part16
import Fujii.HardyHigh.Row0150Part17
import Fujii.HardyHigh.Row0150Part18
import Fujii.HardyHigh.Row0150Part19
import Fujii.HardyHigh.Row0150Part20
import Fujii.HardyHigh.Row0150Part21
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
  ⟨highNodesPart00, Row0150Part00.lo⟩,
  ⟨highNodesPart01, Row0150Part01.lo⟩,
  ⟨highNodesPart02, Row0150Part02.lo⟩,
  ⟨highNodesPart03, Row0150Part03.lo⟩,
  ⟨highNodesPart04, Row0150Part04.lo⟩,
  ⟨highNodesPart05, Row0150Part05.lo⟩,
  ⟨highNodesPart06, Row0150Part06.lo⟩,
  ⟨highNodesPart07, Row0150Part07.lo⟩,
  ⟨highNodesPart08, Row0150Part08.lo⟩,
  ⟨highNodesPart09, Row0150Part09.lo⟩,
  ⟨highNodesPart10, Row0150Part10.lo⟩,
  ⟨highNodesPart11, Row0150Part11.lo⟩,
  ⟨highNodesPart12, Row0150Part12.lo⟩,
  ⟨highNodesPart13, Row0150Part13.lo⟩,
  ⟨highNodesPart14, Row0150Part14.lo⟩,
  ⟨highNodesPart15, Row0150Part15.lo⟩,
  ⟨highNodesPart16, Row0150Part16.lo⟩,
  ⟨highNodesPart17, Row0150Part17.lo⟩,
  ⟨highNodesPart18, Row0150Part18.lo⟩,
  ⟨highNodesPart19, Row0150Part19.lo⟩,
  ⟨highNodesPart20, Row0150Part20.lo⟩,
  ⟨highNodesPart21, Row0150Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xea5a0ec24281be85771b6f9909c2556538f8e02ed0fdeff5c8a3b2d798f7f322b27fa6236e246aa80444569d247ff78f34c7c4f0a561ec0ff2f64bc9b05752489189b7e4f21919035db710054261a7e4bb52c2eac55b3c60708bb72080215919b0650852e6bffdd222145390d3d19fda453aef5db3b2a517c72bd9b844dfa5f4992bcee5ab21a2a04cea5daecbc15cb74dfbd34c7358c3476bbaed5bb980e3c6ace5350db9bc620011f27e97c1075eafc5490e5232aab0e49ba66ddfd7eddf01a775641f2a2393569812605fb4cf4971c801f217d1fe7e98db2054575a2694656c7b3596c6d36914f4089f7c8759f14f9b84d93568900c5aca822e143ca7ace2d25b03a3faab4e9b1a765c57c1d59bf9c86104d9d6ec9ef0371aeee53f52520b840a19b4faf2ff216d50b93076a37899a89588f15b0b08091711968141f154c4306f09ab616427202460e5d9b0a71b0eadfefff6a43047f92d87bda76bf9987998516bd17f540e360cbc593e0d87a1f597f8ed16c0dfd41fe23178d4adb9bd2c085fcc9c46493194716cb45e26c20a86dca251d772544238a0acbc065ee17bfd0e6077a4b7a9e52fcc5c8e2d4e37569b12 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0150Part00.lo_sum,
    Row0150Part01.lo_sum,
    Row0150Part02.lo_sum,
    Row0150Part03.lo_sum,
    Row0150Part04.lo_sum,
    Row0150Part05.lo_sum,
    Row0150Part06.lo_sum,
    Row0150Part07.lo_sum,
    Row0150Part08.lo_sum,
    Row0150Part09.lo_sum,
    Row0150Part10.lo_sum,
    Row0150Part11.lo_sum,
    Row0150Part12.lo_sum,
    Row0150Part13.lo_sum,
    Row0150Part14.lo_sum,
    Row0150Part15.lo_sum,
    Row0150Part16.lo_sum,
    Row0150Part17.lo_sum,
    Row0150Part18.lo_sum,
    Row0150Part19.lo_sum,
    Row0150Part20.lo_sum,
    Row0150Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0150Part00.hi⟩,
  ⟨highNodesPart01, Row0150Part01.hi⟩,
  ⟨highNodesPart02, Row0150Part02.hi⟩,
  ⟨highNodesPart03, Row0150Part03.hi⟩,
  ⟨highNodesPart04, Row0150Part04.hi⟩,
  ⟨highNodesPart05, Row0150Part05.hi⟩,
  ⟨highNodesPart06, Row0150Part06.hi⟩,
  ⟨highNodesPart07, Row0150Part07.hi⟩,
  ⟨highNodesPart08, Row0150Part08.hi⟩,
  ⟨highNodesPart09, Row0150Part09.hi⟩,
  ⟨highNodesPart10, Row0150Part10.hi⟩,
  ⟨highNodesPart11, Row0150Part11.hi⟩,
  ⟨highNodesPart12, Row0150Part12.hi⟩,
  ⟨highNodesPart13, Row0150Part13.hi⟩,
  ⟨highNodesPart14, Row0150Part14.hi⟩,
  ⟨highNodesPart15, Row0150Part15.hi⟩,
  ⟨highNodesPart16, Row0150Part16.hi⟩,
  ⟨highNodesPart17, Row0150Part17.hi⟩,
  ⟨highNodesPart18, Row0150Part18.hi⟩,
  ⟨highNodesPart19, Row0150Part19.hi⟩,
  ⟨highNodesPart20, Row0150Part20.hi⟩,
  ⟨highNodesPart21, Row0150Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xea5a0ec24281be85771b6f9909c2556538f8e02ed0fdeff5c8a3b2d798f7f322b27fa6236e246aa80444569d247ff78f34c7c4f0a561ec0ff2f64bc9b05752489189b7e4f21919035db710054261a7e4bb52c2eac55b3c60708bb72080215919b0650852e6bffdd222145390d3d19fda453aef5db3b2a517c72bd9b844dfa5f4992bcee5ab21a2a04cea5daecbc15cb74dfbd34c7358c3476bbaed5bb980e3c6ace5350db9bc620011f27e97c1075eafc5490e5232aab0e49ba66ddfd7eddf01a775641f2a2393569812605fb4cf4971c801f217d1fe7e98db2054575a2694656c7b3596c6d36914f4089f7c8759f14f9b84d93568900c5aca822e143ca7ace2d25b03a3faab4e9b1a765c57c1d59bf9c86104d9d6ec9ef0371aeee53f52520b840a19b4faf2ff216d50b93076a37899a89588f15b0b08091711968141f154c4306f09ab616427202460e5d9b0a71b0eadfefff6a43047f92d87bda76bf9987998516bd17f540e360cbc593e0d87a1f597f8ed16c0dfd41fe23178d4adb9bd2c085fcc9c46493194716cb45e26c20a86dca251d772544238a0acbc065ee17bfd0e6077a4b7a9e52fcc5c8e2d4e37569b17 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0150Part00.hi_sum,
    Row0150Part01.hi_sum,
    Row0150Part02.hi_sum,
    Row0150Part03.hi_sum,
    Row0150Part04.hi_sum,
    Row0150Part05.hi_sum,
    Row0150Part06.hi_sum,
    Row0150Part07.hi_sum,
    Row0150Part08.hi_sum,
    Row0150Part09.hi_sum,
    Row0150Part10.hi_sum,
    Row0150Part11.hi_sum,
    Row0150Part12.hi_sum,
    Row0150Part13.hi_sum,
    Row0150Part14.hi_sum,
    Row0150Part15.hi_sum,
    Row0150Part16.hi_sum,
    Row0150Part17.hi_sum,
    Row0150Part18.hi_sum,
    Row0150Part19.hi_sum,
    Row0150Part20.hi_sum,
    Row0150Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (149 : Fin 1000) = true := by
  have hlo : (rowAt (149 : Fin 1000).val).lo = 0xea5a0ec24281be85771b6f9909c2556538f8e02ed0fdeff5c8a3b2d798f7f322b27fa6236e246aa80444569d247ff78f34c7c4f0a561ec0ff2f64bc9b05752489189b7e4f21919035db710054261a7e4bb52c2eac55b3c60708bb72080215919b0650852e6bffdd222145390d3d19fda453aef5db3b2a517c72bd9b844dfa5f4992bcee5ab21a2a04cea5daecbc15cb74dfbd34c7358c3476bbaed5bb980e3c6ace5350db9bc620011f27e97c1075eafc5490e5232aab0e49ba66ddfd7eddf01a775641f2a2393569812605fb4cf4971c801f217d1fe7e98db2054575a2694656c7b3596c6d36914f4089f7c8759f14f9b84d93568900c5aca822e143ca7ace2d25b03a3faab4e9b1a765c57c1d59bf9c86104d9d6ec9ef0371aeee53f52520b840a19b4faf2ff216d50b93076a37899a89588f15b0b08091711968141f154c4306f09ab616427202460e5d9b0a71b0eadfefff6a43047f92d87bda76bf9987998516bd17f540e360cbc593e0d87a1f597f8ed16c0dfd41fe23178d4adb9bd2c085fcc9c46493194716cb45e26c20a86dca251d772544238a0acbc065ee17bfd0e6077a4b7a9e52fcc5c8e2d4e37569b12 := by decide +kernel
  have hden : bracketDen (focusAt (149 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xea5a0ec24281be85771b6f9909c2556538f8e02ed0fdeff5c8a3b2d798f7f322b27fa6236e246aa80444569d247ff78f34c7c4f0a561ec0ff2f64bc9b05752489189b7e4f21919035db710054261a7e4bb52c2eac55b3c60708bb72080215919b0650852e6bffdd222145390d3d19fda453aef5db3b2a517c72bd9b844dfa5f4992bcee5ab21a2a04cea5daecbc15cb74dfbd34c7358c3476bbaed5bb980e3c6ace5350db9bc620011f27e97c1075eafc5490e5232aab0e49ba66ddfd7eddf01a775641f2a2393569812605fb4cf4971c801f217d1fe7e98db2054575a2694656c7b3596c6d36914f4089f7c8759f14f9b84d93568900c5aca822e143ca7ace2d25b03a3faab4e9b1a765c57c1d59bf9c86104d9d6ec9ef0371aeee53f52520b840a19b4faf2ff216d50b93076a37899a89588f15b0b08091711968141f154c4306f09ab616427202460e5d9b0a71b0eadfefff6a43047f92d87bda76bf9987998516bd17f540e360cbc593e0d87a1f597f8ed16c0dfd41fe23178d4adb9bd2c085fcc9c46493194716cb45e26c20a86dca251d772544238a0acbc065ee17bfd0e6077a4b7a9e52fcc5c8e2d4e37569b12 : ℤ) + 5 = 0xea5a0ec24281be85771b6f9909c2556538f8e02ed0fdeff5c8a3b2d798f7f322b27fa6236e246aa80444569d247ff78f34c7c4f0a561ec0ff2f64bc9b05752489189b7e4f21919035db710054261a7e4bb52c2eac55b3c60708bb72080215919b0650852e6bffdd222145390d3d19fda453aef5db3b2a517c72bd9b844dfa5f4992bcee5ab21a2a04cea5daecbc15cb74dfbd34c7358c3476bbaed5bb980e3c6ace5350db9bc620011f27e97c1075eafc5490e5232aab0e49ba66ddfd7eddf01a775641f2a2393569812605fb4cf4971c801f217d1fe7e98db2054575a2694656c7b3596c6d36914f4089f7c8759f14f9b84d93568900c5aca822e143ca7ace2d25b03a3faab4e9b1a765c57c1d59bf9c86104d9d6ec9ef0371aeee53f52520b840a19b4faf2ff216d50b93076a37899a89588f15b0b08091711968141f154c4306f09ab616427202460e5d9b0a71b0eadfefff6a43047f92d87bda76bf9987998516bd17f540e360cbc593e0d87a1f597f8ed16c0dfd41fe23178d4adb9bd2c085fcc9c46493194716cb45e26c20a86dca251d772544238a0acbc065ee17bfd0e6077a4b7a9e52fcc5c8e2d4e37569b17 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0150 :
    betaHardy (catalogLo (149 : Fin 1000)) * betaHardy (catalogHi (149 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
