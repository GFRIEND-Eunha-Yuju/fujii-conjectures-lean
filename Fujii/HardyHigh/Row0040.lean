import Fujii.HardyHigh.Row0040Part00
import Fujii.HardyHigh.Row0040Part01
import Fujii.HardyHigh.Row0040Part02
import Fujii.HardyHigh.Row0040Part03
import Fujii.HardyHigh.Row0040Part04
import Fujii.HardyHigh.Row0040Part05
import Fujii.HardyHigh.Row0040Part06
import Fujii.HardyHigh.Row0040Part07
import Fujii.HardyHigh.Row0040Part08
import Fujii.HardyHigh.Row0040Part09
import Fujii.HardyHigh.Row0040Part10
import Fujii.HardyHigh.Row0040Part11
import Fujii.HardyHigh.Row0040Part12
import Fujii.HardyHigh.Row0040Part13
import Fujii.HardyHigh.Row0040Part14
import Fujii.HardyHigh.Row0040Part15
import Fujii.HardyHigh.Row0040Part16
import Fujii.HardyHigh.Row0040Part17
import Fujii.HardyHigh.Row0040Part18
import Fujii.HardyHigh.Row0040Part19
import Fujii.HardyHigh.Row0040Part20
import Fujii.HardyHigh.Row0040Part21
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
  ⟨highNodesPart00, Row0040Part00.lo⟩,
  ⟨highNodesPart01, Row0040Part01.lo⟩,
  ⟨highNodesPart02, Row0040Part02.lo⟩,
  ⟨highNodesPart03, Row0040Part03.lo⟩,
  ⟨highNodesPart04, Row0040Part04.lo⟩,
  ⟨highNodesPart05, Row0040Part05.lo⟩,
  ⟨highNodesPart06, Row0040Part06.lo⟩,
  ⟨highNodesPart07, Row0040Part07.lo⟩,
  ⟨highNodesPart08, Row0040Part08.lo⟩,
  ⟨highNodesPart09, Row0040Part09.lo⟩,
  ⟨highNodesPart10, Row0040Part10.lo⟩,
  ⟨highNodesPart11, Row0040Part11.lo⟩,
  ⟨highNodesPart12, Row0040Part12.lo⟩,
  ⟨highNodesPart13, Row0040Part13.lo⟩,
  ⟨highNodesPart14, Row0040Part14.lo⟩,
  ⟨highNodesPart15, Row0040Part15.lo⟩,
  ⟨highNodesPart16, Row0040Part16.lo⟩,
  ⟨highNodesPart17, Row0040Part17.lo⟩,
  ⟨highNodesPart18, Row0040Part18.lo⟩,
  ⟨highNodesPart19, Row0040Part19.lo⟩,
  ⟨highNodesPart20, Row0040Part20.lo⟩,
  ⟨highNodesPart21, Row0040Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x53aaa9f7f3d532e7a59dae5ba411eaebfd8389c6dd7af6a5b4852bce74f63a383e2796ae7f122c7c2bde0f6901f85acadc45f5308bae1832c4b4dca4c869e60a193a32674bf6a9175719869da55ec4905fadbf8b09628977b2cd903d3b96c5dd4c4ba722e265b024d5f6eb2bf5912f2db0da208edee98d7313bca44470ddde714efab0bb9af165179c4b55183134bd6ae37a32495bf80946ab86a8780031c72a73b7b96acf084585d400dff4cc2bcc6d4ab76925279d7f8dd888a1d53a6d0c5ac57dd68f8c6970fbd1b74b7359208114390b0da61f6b69074082cd3d43a54f306915934e7d23068b12a79133ca6eeb96b7b47f1a28a6fa64c904cd922c48fafc758197e0cad2af1dd57f036ae51535c38598efd2dbab04ace844eac7db1f94b85af4b6125cd07e1f02358e314e4c3bb95f1892c2f581e338547dc585640797b10ef4e8d5cf66e222957c8b4728369b8f7d7fdf659724464826dc026657dbb1f1948058bdf3b3e8295e45e8e4be71030fab0eadeae0c44402cb32edb4677f46148d9f2b03b84112ed30efe02fc42b0649f077c2769a83e9388f195a18236203861b2a750bb483140727fa0e210abffda45e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0040Part00.lo_sum,
    Row0040Part01.lo_sum,
    Row0040Part02.lo_sum,
    Row0040Part03.lo_sum,
    Row0040Part04.lo_sum,
    Row0040Part05.lo_sum,
    Row0040Part06.lo_sum,
    Row0040Part07.lo_sum,
    Row0040Part08.lo_sum,
    Row0040Part09.lo_sum,
    Row0040Part10.lo_sum,
    Row0040Part11.lo_sum,
    Row0040Part12.lo_sum,
    Row0040Part13.lo_sum,
    Row0040Part14.lo_sum,
    Row0040Part15.lo_sum,
    Row0040Part16.lo_sum,
    Row0040Part17.lo_sum,
    Row0040Part18.lo_sum,
    Row0040Part19.lo_sum,
    Row0040Part20.lo_sum,
    Row0040Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0040Part00.hi⟩,
  ⟨highNodesPart01, Row0040Part01.hi⟩,
  ⟨highNodesPart02, Row0040Part02.hi⟩,
  ⟨highNodesPart03, Row0040Part03.hi⟩,
  ⟨highNodesPart04, Row0040Part04.hi⟩,
  ⟨highNodesPart05, Row0040Part05.hi⟩,
  ⟨highNodesPart06, Row0040Part06.hi⟩,
  ⟨highNodesPart07, Row0040Part07.hi⟩,
  ⟨highNodesPart08, Row0040Part08.hi⟩,
  ⟨highNodesPart09, Row0040Part09.hi⟩,
  ⟨highNodesPart10, Row0040Part10.hi⟩,
  ⟨highNodesPart11, Row0040Part11.hi⟩,
  ⟨highNodesPart12, Row0040Part12.hi⟩,
  ⟨highNodesPart13, Row0040Part13.hi⟩,
  ⟨highNodesPart14, Row0040Part14.hi⟩,
  ⟨highNodesPart15, Row0040Part15.hi⟩,
  ⟨highNodesPart16, Row0040Part16.hi⟩,
  ⟨highNodesPart17, Row0040Part17.hi⟩,
  ⟨highNodesPart18, Row0040Part18.hi⟩,
  ⟨highNodesPart19, Row0040Part19.hi⟩,
  ⟨highNodesPart20, Row0040Part20.hi⟩,
  ⟨highNodesPart21, Row0040Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x53aaa9f7f3d532e7a59dae5ba411eaebfd8389c6dd7af6a5b4852bce74f63a383e2796ae7f122c7c2bde0f6901f85acadc45f5308bae1832c4b4dca4c869e60a193a32674bf6a9175719869da55ec4905fadbf8b09628977b2cd903d3b96c5dd4c4ba722e265b024d5f6eb2bf5912f2db0da208edee98d7313bca44470ddde714efab0bb9af165179c4b55183134bd6ae37a32495bf80946ab86a8780031c72a73b7b96acf084585d400dff4cc2bcc6d4ab76925279d7f8dd888a1d53a6d0c5ac57dd68f8c6970fbd1b74b7359208114390b0da61f6b69074082cd3d43a54f306915934e7d23068b12a79133ca6eeb96b7b47f1a28a6fa64c904cd922c48fafc758197e0cad2af1dd57f036ae51535c38598efd2dbab04ace844eac7db1f94b85af4b6125cd07e1f02358e314e4c3bb95f1892c2f581e338547dc585640797b10ef4e8d5cf66e222957c8b4728369b8f7d7fdf659724464826dc026657dbb1f1948058bdf3b3e8295e45e8e4be71030fab0eadeae0c44402cb32edb4677f46148d9f2b03b84112ed30efe02fc42b0649f077c2769a83e9388f195a18236203861b2a750bb483140727fa0e210abffda463 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0040Part00.hi_sum,
    Row0040Part01.hi_sum,
    Row0040Part02.hi_sum,
    Row0040Part03.hi_sum,
    Row0040Part04.hi_sum,
    Row0040Part05.hi_sum,
    Row0040Part06.hi_sum,
    Row0040Part07.hi_sum,
    Row0040Part08.hi_sum,
    Row0040Part09.hi_sum,
    Row0040Part10.hi_sum,
    Row0040Part11.hi_sum,
    Row0040Part12.hi_sum,
    Row0040Part13.hi_sum,
    Row0040Part14.hi_sum,
    Row0040Part15.hi_sum,
    Row0040Part16.hi_sum,
    Row0040Part17.hi_sum,
    Row0040Part18.hi_sum,
    Row0040Part19.hi_sum,
    Row0040Part20.hi_sum,
    Row0040Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (39 : Fin 1000) = true := by
  have hlo : (rowAt (39 : Fin 1000).val).lo = 0x53aaa9f7f3d532e7a59dae5ba411eaebfd8389c6dd7af6a5b4852bce74f63a383e2796ae7f122c7c2bde0f6901f85acadc45f5308bae1832c4b4dca4c869e60a193a32674bf6a9175719869da55ec4905fadbf8b09628977b2cd903d3b96c5dd4c4ba722e265b024d5f6eb2bf5912f2db0da208edee98d7313bca44470ddde714efab0bb9af165179c4b55183134bd6ae37a32495bf80946ab86a8780031c72a73b7b96acf084585d400dff4cc2bcc6d4ab76925279d7f8dd888a1d53a6d0c5ac57dd68f8c6970fbd1b74b7359208114390b0da61f6b69074082cd3d43a54f306915934e7d23068b12a79133ca6eeb96b7b47f1a28a6fa64c904cd922c48fafc758197e0cad2af1dd57f036ae51535c38598efd2dbab04ace844eac7db1f94b85af4b6125cd07e1f02358e314e4c3bb95f1892c2f581e338547dc585640797b10ef4e8d5cf66e222957c8b4728369b8f7d7fdf659724464826dc026657dbb1f1948058bdf3b3e8295e45e8e4be71030fab0eadeae0c44402cb32edb4677f46148d9f2b03b84112ed30efe02fc42b0649f077c2769a83e9388f195a18236203861b2a750bb483140727fa0e210abffda45e := by decide +kernel
  have hden : bracketDen (focusAt (39 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x53aaa9f7f3d532e7a59dae5ba411eaebfd8389c6dd7af6a5b4852bce74f63a383e2796ae7f122c7c2bde0f6901f85acadc45f5308bae1832c4b4dca4c869e60a193a32674bf6a9175719869da55ec4905fadbf8b09628977b2cd903d3b96c5dd4c4ba722e265b024d5f6eb2bf5912f2db0da208edee98d7313bca44470ddde714efab0bb9af165179c4b55183134bd6ae37a32495bf80946ab86a8780031c72a73b7b96acf084585d400dff4cc2bcc6d4ab76925279d7f8dd888a1d53a6d0c5ac57dd68f8c6970fbd1b74b7359208114390b0da61f6b69074082cd3d43a54f306915934e7d23068b12a79133ca6eeb96b7b47f1a28a6fa64c904cd922c48fafc758197e0cad2af1dd57f036ae51535c38598efd2dbab04ace844eac7db1f94b85af4b6125cd07e1f02358e314e4c3bb95f1892c2f581e338547dc585640797b10ef4e8d5cf66e222957c8b4728369b8f7d7fdf659724464826dc026657dbb1f1948058bdf3b3e8295e45e8e4be71030fab0eadeae0c44402cb32edb4677f46148d9f2b03b84112ed30efe02fc42b0649f077c2769a83e9388f195a18236203861b2a750bb483140727fa0e210abffda45e : ℤ) + 5 = 0x53aaa9f7f3d532e7a59dae5ba411eaebfd8389c6dd7af6a5b4852bce74f63a383e2796ae7f122c7c2bde0f6901f85acadc45f5308bae1832c4b4dca4c869e60a193a32674bf6a9175719869da55ec4905fadbf8b09628977b2cd903d3b96c5dd4c4ba722e265b024d5f6eb2bf5912f2db0da208edee98d7313bca44470ddde714efab0bb9af165179c4b55183134bd6ae37a32495bf80946ab86a8780031c72a73b7b96acf084585d400dff4cc2bcc6d4ab76925279d7f8dd888a1d53a6d0c5ac57dd68f8c6970fbd1b74b7359208114390b0da61f6b69074082cd3d43a54f306915934e7d23068b12a79133ca6eeb96b7b47f1a28a6fa64c904cd922c48fafc758197e0cad2af1dd57f036ae51535c38598efd2dbab04ace844eac7db1f94b85af4b6125cd07e1f02358e314e4c3bb95f1892c2f581e338547dc585640797b10ef4e8d5cf66e222957c8b4728369b8f7d7fdf659724464826dc026657dbb1f1948058bdf3b3e8295e45e8e4be71030fab0eadeae0c44402cb32edb4677f46148d9f2b03b84112ed30efe02fc42b0649f077c2769a83e9388f195a18236203861b2a750bb483140727fa0e210abffda463 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0040 :
    betaHardy (catalogLo (39 : Fin 1000)) * betaHardy (catalogHi (39 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
