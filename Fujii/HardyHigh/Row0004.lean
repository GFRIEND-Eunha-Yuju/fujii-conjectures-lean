import Fujii.HardyHigh.Row0004Part00
import Fujii.HardyHigh.Row0004Part01
import Fujii.HardyHigh.Row0004Part02
import Fujii.HardyHigh.Row0004Part03
import Fujii.HardyHigh.Row0004Part04
import Fujii.HardyHigh.Row0004Part05
import Fujii.HardyHigh.Row0004Part06
import Fujii.HardyHigh.Row0004Part07
import Fujii.HardyHigh.Row0004Part08
import Fujii.HardyHigh.Row0004Part09
import Fujii.HardyHigh.Row0004Part10
import Fujii.HardyHigh.Row0004Part11
import Fujii.HardyHigh.Row0004Part12
import Fujii.HardyHigh.Row0004Part13
import Fujii.HardyHigh.Row0004Part14
import Fujii.HardyHigh.Row0004Part15
import Fujii.HardyHigh.Row0004Part16
import Fujii.HardyHigh.Row0004Part17
import Fujii.HardyHigh.Row0004Part18
import Fujii.HardyHigh.Row0004Part19
import Fujii.HardyHigh.Row0004Part20
import Fujii.HardyHigh.Row0004Part21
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
  ⟨highNodesPart00, Row0004Part00.lo⟩,
  ⟨highNodesPart01, Row0004Part01.lo⟩,
  ⟨highNodesPart02, Row0004Part02.lo⟩,
  ⟨highNodesPart03, Row0004Part03.lo⟩,
  ⟨highNodesPart04, Row0004Part04.lo⟩,
  ⟨highNodesPart05, Row0004Part05.lo⟩,
  ⟨highNodesPart06, Row0004Part06.lo⟩,
  ⟨highNodesPart07, Row0004Part07.lo⟩,
  ⟨highNodesPart08, Row0004Part08.lo⟩,
  ⟨highNodesPart09, Row0004Part09.lo⟩,
  ⟨highNodesPart10, Row0004Part10.lo⟩,
  ⟨highNodesPart11, Row0004Part11.lo⟩,
  ⟨highNodesPart12, Row0004Part12.lo⟩,
  ⟨highNodesPart13, Row0004Part13.lo⟩,
  ⟨highNodesPart14, Row0004Part14.lo⟩,
  ⟨highNodesPart15, Row0004Part15.lo⟩,
  ⟨highNodesPart16, Row0004Part16.lo⟩,
  ⟨highNodesPart17, Row0004Part17.lo⟩,
  ⟨highNodesPart18, Row0004Part18.lo⟩,
  ⟨highNodesPart19, Row0004Part19.lo⟩,
  ⟨highNodesPart20, Row0004Part20.lo⟩,
  ⟨highNodesPart21, Row0004Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x1057b519659451a6d96fb8dbb829dd8a7dd6e3f5fd2a87c6d73163efb221f507c3d93aaee6d07cbe6ca16fee6dc781e05fba9313b5125c0118424b5f3f0d7c82927ea2b8970e69a0bf7554fefd73b789b83ca656bd3d6e1f2fa30940578ac46865b25c006b958133297cc6b354139a52c0f7e6eb9050923e35a581aeb7dd2f23be9d801f4845d5d65102d2b0ff3e8030b64a456419ed01e65a04815a7473d7ef24172e8474602f3187ecefc6473e4161453ebc445087047aa10402c9ff1f25f6eed32e62f02ba4543eefcf57583ca19fcc12b9b461badc62273cec10bb0178c114cd0d03cdffdee7a50034976fcb1285b97b2d38e42a60854a148737d76c784d67c0b864ae7e42ee41bf145f8a408a661e121b20db57c1b3d9ada34d45f433febb470be6c518f9cde32a1ed2225c4ac83857c654af1e604eb8e5a8f50ca3428faa7772293f83de14ee550fb6bddab86e49381c5575999ece91881e222a2a6f51f214f86e3e41934ea5196cfc5b9edf22afefebde2fbbdb971f9d8d2a28dfbca537333fb043d6d37a512fe9ed80b48a0ffbf8595cb9b31cd9935634ec22b63d06c2765d3f86a1f779b17a0a0d6a698d1839 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0004Part00.lo_sum,
    Row0004Part01.lo_sum,
    Row0004Part02.lo_sum,
    Row0004Part03.lo_sum,
    Row0004Part04.lo_sum,
    Row0004Part05.lo_sum,
    Row0004Part06.lo_sum,
    Row0004Part07.lo_sum,
    Row0004Part08.lo_sum,
    Row0004Part09.lo_sum,
    Row0004Part10.lo_sum,
    Row0004Part11.lo_sum,
    Row0004Part12.lo_sum,
    Row0004Part13.lo_sum,
    Row0004Part14.lo_sum,
    Row0004Part15.lo_sum,
    Row0004Part16.lo_sum,
    Row0004Part17.lo_sum,
    Row0004Part18.lo_sum,
    Row0004Part19.lo_sum,
    Row0004Part20.lo_sum,
    Row0004Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0004Part00.hi⟩,
  ⟨highNodesPart01, Row0004Part01.hi⟩,
  ⟨highNodesPart02, Row0004Part02.hi⟩,
  ⟨highNodesPart03, Row0004Part03.hi⟩,
  ⟨highNodesPart04, Row0004Part04.hi⟩,
  ⟨highNodesPart05, Row0004Part05.hi⟩,
  ⟨highNodesPart06, Row0004Part06.hi⟩,
  ⟨highNodesPart07, Row0004Part07.hi⟩,
  ⟨highNodesPart08, Row0004Part08.hi⟩,
  ⟨highNodesPart09, Row0004Part09.hi⟩,
  ⟨highNodesPart10, Row0004Part10.hi⟩,
  ⟨highNodesPart11, Row0004Part11.hi⟩,
  ⟨highNodesPart12, Row0004Part12.hi⟩,
  ⟨highNodesPart13, Row0004Part13.hi⟩,
  ⟨highNodesPart14, Row0004Part14.hi⟩,
  ⟨highNodesPart15, Row0004Part15.hi⟩,
  ⟨highNodesPart16, Row0004Part16.hi⟩,
  ⟨highNodesPart17, Row0004Part17.hi⟩,
  ⟨highNodesPart18, Row0004Part18.hi⟩,
  ⟨highNodesPart19, Row0004Part19.hi⟩,
  ⟨highNodesPart20, Row0004Part20.hi⟩,
  ⟨highNodesPart21, Row0004Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x1057b519659451a6d96fb8dbb829dd8a7dd6e3f5fd2a87c6d73163efb221f507c3d93aaee6d07cbe6ca16fee6dc781e05fba9313b5125c0118424b5f3f0d7c82927ea2b8970e69a0bf7554fefd73b789b83ca656bd3d6e1f2fa30940578ac46865b25c006b958133297cc6b354139a52c0f7e6eb9050923e35a581aeb7dd2f23be9d801f4845d5d65102d2b0ff3e8030b64a456419ed01e65a04815a7473d7ef24172e8474602f3187ecefc6473e4161453ebc445087047aa10402c9ff1f25f6eed32e62f02ba4543eefcf57583ca19fcc12b9b461badc62273cec10bb0178c114cd0d03cdffdee7a50034976fcb1285b97b2d38e42a60854a148737d76c784d67c0b864ae7e42ee41bf145f8a408a661e121b20db57c1b3d9ada34d45f433febb470be6c518f9cde32a1ed2225c4ac83857c654af1e604eb8e5a8f50ca3428faa7772293f83de14ee550fb6bddab86e49381c5575999ece91881e222a2a6f51f214f86e3e41934ea5196cfc5b9edf22afefebde2fbbdb971f9d8d2a28dfbca537333fb043d6d37a512fe9ed80b48a0ffbf8595cb9b31cd9935634ec22b63d06c2765d3f86a1f779b17a0a0d6a698d183e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0004Part00.hi_sum,
    Row0004Part01.hi_sum,
    Row0004Part02.hi_sum,
    Row0004Part03.hi_sum,
    Row0004Part04.hi_sum,
    Row0004Part05.hi_sum,
    Row0004Part06.hi_sum,
    Row0004Part07.hi_sum,
    Row0004Part08.hi_sum,
    Row0004Part09.hi_sum,
    Row0004Part10.hi_sum,
    Row0004Part11.hi_sum,
    Row0004Part12.hi_sum,
    Row0004Part13.hi_sum,
    Row0004Part14.hi_sum,
    Row0004Part15.hi_sum,
    Row0004Part16.hi_sum,
    Row0004Part17.hi_sum,
    Row0004Part18.hi_sum,
    Row0004Part19.hi_sum,
    Row0004Part20.hi_sum,
    Row0004Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (3 : Fin 1000) = true := by
  have hlo : (rowAt (3 : Fin 1000).val).lo = 0x1057b519659451a6d96fb8dbb829dd8a7dd6e3f5fd2a87c6d73163efb221f507c3d93aaee6d07cbe6ca16fee6dc781e05fba9313b5125c0118424b5f3f0d7c82927ea2b8970e69a0bf7554fefd73b789b83ca656bd3d6e1f2fa30940578ac46865b25c006b958133297cc6b354139a52c0f7e6eb9050923e35a581aeb7dd2f23be9d801f4845d5d65102d2b0ff3e8030b64a456419ed01e65a04815a7473d7ef24172e8474602f3187ecefc6473e4161453ebc445087047aa10402c9ff1f25f6eed32e62f02ba4543eefcf57583ca19fcc12b9b461badc62273cec10bb0178c114cd0d03cdffdee7a50034976fcb1285b97b2d38e42a60854a148737d76c784d67c0b864ae7e42ee41bf145f8a408a661e121b20db57c1b3d9ada34d45f433febb470be6c518f9cde32a1ed2225c4ac83857c654af1e604eb8e5a8f50ca3428faa7772293f83de14ee550fb6bddab86e49381c5575999ece91881e222a2a6f51f214f86e3e41934ea5196cfc5b9edf22afefebde2fbbdb971f9d8d2a28dfbca537333fb043d6d37a512fe9ed80b48a0ffbf8595cb9b31cd9935634ec22b63d06c2765d3f86a1f779b17a0a0d6a698d1839 := by decide +kernel
  have hden : bracketDen (focusAt (3 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x1057b519659451a6d96fb8dbb829dd8a7dd6e3f5fd2a87c6d73163efb221f507c3d93aaee6d07cbe6ca16fee6dc781e05fba9313b5125c0118424b5f3f0d7c82927ea2b8970e69a0bf7554fefd73b789b83ca656bd3d6e1f2fa30940578ac46865b25c006b958133297cc6b354139a52c0f7e6eb9050923e35a581aeb7dd2f23be9d801f4845d5d65102d2b0ff3e8030b64a456419ed01e65a04815a7473d7ef24172e8474602f3187ecefc6473e4161453ebc445087047aa10402c9ff1f25f6eed32e62f02ba4543eefcf57583ca19fcc12b9b461badc62273cec10bb0178c114cd0d03cdffdee7a50034976fcb1285b97b2d38e42a60854a148737d76c784d67c0b864ae7e42ee41bf145f8a408a661e121b20db57c1b3d9ada34d45f433febb470be6c518f9cde32a1ed2225c4ac83857c654af1e604eb8e5a8f50ca3428faa7772293f83de14ee550fb6bddab86e49381c5575999ece91881e222a2a6f51f214f86e3e41934ea5196cfc5b9edf22afefebde2fbbdb971f9d8d2a28dfbca537333fb043d6d37a512fe9ed80b48a0ffbf8595cb9b31cd9935634ec22b63d06c2765d3f86a1f779b17a0a0d6a698d1839 : ℤ) + 5 = 0x1057b519659451a6d96fb8dbb829dd8a7dd6e3f5fd2a87c6d73163efb221f507c3d93aaee6d07cbe6ca16fee6dc781e05fba9313b5125c0118424b5f3f0d7c82927ea2b8970e69a0bf7554fefd73b789b83ca656bd3d6e1f2fa30940578ac46865b25c006b958133297cc6b354139a52c0f7e6eb9050923e35a581aeb7dd2f23be9d801f4845d5d65102d2b0ff3e8030b64a456419ed01e65a04815a7473d7ef24172e8474602f3187ecefc6473e4161453ebc445087047aa10402c9ff1f25f6eed32e62f02ba4543eefcf57583ca19fcc12b9b461badc62273cec10bb0178c114cd0d03cdffdee7a50034976fcb1285b97b2d38e42a60854a148737d76c784d67c0b864ae7e42ee41bf145f8a408a661e121b20db57c1b3d9ada34d45f433febb470be6c518f9cde32a1ed2225c4ac83857c654af1e604eb8e5a8f50ca3428faa7772293f83de14ee550fb6bddab86e49381c5575999ece91881e222a2a6f51f214f86e3e41934ea5196cfc5b9edf22afefebde2fbbdb971f9d8d2a28dfbca537333fb043d6d37a512fe9ed80b48a0ffbf8595cb9b31cd9935634ec22b63d06c2765d3f86a1f779b17a0a0d6a698d183e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0004 :
    betaHardy (catalogLo (3 : Fin 1000)) * betaHardy (catalogHi (3 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
