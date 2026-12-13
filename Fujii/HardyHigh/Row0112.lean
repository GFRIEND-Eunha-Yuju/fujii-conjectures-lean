import Fujii.HardyHigh.Row0112Part00
import Fujii.HardyHigh.Row0112Part01
import Fujii.HardyHigh.Row0112Part02
import Fujii.HardyHigh.Row0112Part03
import Fujii.HardyHigh.Row0112Part04
import Fujii.HardyHigh.Row0112Part05
import Fujii.HardyHigh.Row0112Part06
import Fujii.HardyHigh.Row0112Part07
import Fujii.HardyHigh.Row0112Part08
import Fujii.HardyHigh.Row0112Part09
import Fujii.HardyHigh.Row0112Part10
import Fujii.HardyHigh.Row0112Part11
import Fujii.HardyHigh.Row0112Part12
import Fujii.HardyHigh.Row0112Part13
import Fujii.HardyHigh.Row0112Part14
import Fujii.HardyHigh.Row0112Part15
import Fujii.HardyHigh.Row0112Part16
import Fujii.HardyHigh.Row0112Part17
import Fujii.HardyHigh.Row0112Part18
import Fujii.HardyHigh.Row0112Part19
import Fujii.HardyHigh.Row0112Part20
import Fujii.HardyHigh.Row0112Part21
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
  ⟨highNodesPart00, Row0112Part00.lo⟩,
  ⟨highNodesPart01, Row0112Part01.lo⟩,
  ⟨highNodesPart02, Row0112Part02.lo⟩,
  ⟨highNodesPart03, Row0112Part03.lo⟩,
  ⟨highNodesPart04, Row0112Part04.lo⟩,
  ⟨highNodesPart05, Row0112Part05.lo⟩,
  ⟨highNodesPart06, Row0112Part06.lo⟩,
  ⟨highNodesPart07, Row0112Part07.lo⟩,
  ⟨highNodesPart08, Row0112Part08.lo⟩,
  ⟨highNodesPart09, Row0112Part09.lo⟩,
  ⟨highNodesPart10, Row0112Part10.lo⟩,
  ⟨highNodesPart11, Row0112Part11.lo⟩,
  ⟨highNodesPart12, Row0112Part12.lo⟩,
  ⟨highNodesPart13, Row0112Part13.lo⟩,
  ⟨highNodesPart14, Row0112Part14.lo⟩,
  ⟨highNodesPart15, Row0112Part15.lo⟩,
  ⟨highNodesPart16, Row0112Part16.lo⟩,
  ⟨highNodesPart17, Row0112Part17.lo⟩,
  ⟨highNodesPart18, Row0112Part18.lo⟩,
  ⟨highNodesPart19, Row0112Part19.lo⟩,
  ⟨highNodesPart20, Row0112Part20.lo⟩,
  ⟨highNodesPart21, Row0112Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb95fbe3ddee3738697ca346891fcd798a2cce6dea1bf8a3988153b4baa7bb6d89800e45b6c64ea83e7b80db0433233846fbac1b71d5d47647a55e2f080a9ff8c01ccef7288e8bf469da8a25c176e7e3c22e4520b2ae706c187a64cd52237dbcf7d401cb2b9ad2fdcc3b47fc168e97cba6d9f98ec66149c7b469446908ce97f467558fabc622c8902cf0182539ef0ef3746c369e3ddbe284988433b061df24687c864d257c5dfb8553ba40eb15e811e61bbc4315d43d344cb30a8b87bef972468f2aec40e10c6aff77161c5a21c9a7b39021a3ca610623c76ec8f1ed2e271e3b511c0576379cb945347a4a2a49055a527de45d0905353b68d0b4c71521355356b07ab083ee66ac35f4e055bc28cb0a1bb795a21485c02464d1f453388542e343ae7b6b02616071396e8def675795c4f484f88334fdf537b0a00ef0d8e5b82178263c6f58b2056edf1adf348ce554a1af9a4a8825831d2400be240fa72ffda1647d0e7ff536ecba633e4fd6624509c3e4578f83535ae4d30fa7748913cdcad69cb7f7685d917e0e33a9a40731c7ca27ed392c7d3ee2e38ef8ed50461ab5389ce5d40ae704593cae6023cf6fb96f15eb01c52 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0112Part00.lo_sum,
    Row0112Part01.lo_sum,
    Row0112Part02.lo_sum,
    Row0112Part03.lo_sum,
    Row0112Part04.lo_sum,
    Row0112Part05.lo_sum,
    Row0112Part06.lo_sum,
    Row0112Part07.lo_sum,
    Row0112Part08.lo_sum,
    Row0112Part09.lo_sum,
    Row0112Part10.lo_sum,
    Row0112Part11.lo_sum,
    Row0112Part12.lo_sum,
    Row0112Part13.lo_sum,
    Row0112Part14.lo_sum,
    Row0112Part15.lo_sum,
    Row0112Part16.lo_sum,
    Row0112Part17.lo_sum,
    Row0112Part18.lo_sum,
    Row0112Part19.lo_sum,
    Row0112Part20.lo_sum,
    Row0112Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0112Part00.hi⟩,
  ⟨highNodesPart01, Row0112Part01.hi⟩,
  ⟨highNodesPart02, Row0112Part02.hi⟩,
  ⟨highNodesPart03, Row0112Part03.hi⟩,
  ⟨highNodesPart04, Row0112Part04.hi⟩,
  ⟨highNodesPart05, Row0112Part05.hi⟩,
  ⟨highNodesPart06, Row0112Part06.hi⟩,
  ⟨highNodesPart07, Row0112Part07.hi⟩,
  ⟨highNodesPart08, Row0112Part08.hi⟩,
  ⟨highNodesPart09, Row0112Part09.hi⟩,
  ⟨highNodesPart10, Row0112Part10.hi⟩,
  ⟨highNodesPart11, Row0112Part11.hi⟩,
  ⟨highNodesPart12, Row0112Part12.hi⟩,
  ⟨highNodesPart13, Row0112Part13.hi⟩,
  ⟨highNodesPart14, Row0112Part14.hi⟩,
  ⟨highNodesPart15, Row0112Part15.hi⟩,
  ⟨highNodesPart16, Row0112Part16.hi⟩,
  ⟨highNodesPart17, Row0112Part17.hi⟩,
  ⟨highNodesPart18, Row0112Part18.hi⟩,
  ⟨highNodesPart19, Row0112Part19.hi⟩,
  ⟨highNodesPart20, Row0112Part20.hi⟩,
  ⟨highNodesPart21, Row0112Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb95fbe3ddee3738697ca346891fcd798a2cce6dea1bf8a3988153b4baa7bb6d89800e45b6c64ea83e7b80db0433233846fbac1b71d5d47647a55e2f080a9ff8c01ccef7288e8bf469da8a25c176e7e3c22e4520b2ae706c187a64cd52237dbcf7d401cb2b9ad2fdcc3b47fc168e97cba6d9f98ec66149c7b469446908ce97f467558fabc622c8902cf0182539ef0ef3746c369e3ddbe284988433b061df24687c864d257c5dfb8553ba40eb15e811e61bbc4315d43d344cb30a8b87bef972468f2aec40e10c6aff77161c5a21c9a7b39021a3ca610623c76ec8f1ed2e271e3b511c0576379cb945347a4a2a49055a527de45d0905353b68d0b4c71521355356b07ab083ee66ac35f4e055bc28cb0a1bb795a21485c02464d1f453388542e343ae7b6b02616071396e8def675795c4f484f88334fdf537b0a00ef0d8e5b82178263c6f58b2056edf1adf348ce554a1af9a4a8825831d2400be240fa72ffda1647d0e7ff536ecba633e4fd6624509c3e4578f83535ae4d30fa7748913cdcad69cb7f7685d917e0e33a9a40731c7ca27ed392c7d3ee2e38ef8ed50461ab5389ce5d40ae704593cae6023cf6fb96f15eb01c57 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0112Part00.hi_sum,
    Row0112Part01.hi_sum,
    Row0112Part02.hi_sum,
    Row0112Part03.hi_sum,
    Row0112Part04.hi_sum,
    Row0112Part05.hi_sum,
    Row0112Part06.hi_sum,
    Row0112Part07.hi_sum,
    Row0112Part08.hi_sum,
    Row0112Part09.hi_sum,
    Row0112Part10.hi_sum,
    Row0112Part11.hi_sum,
    Row0112Part12.hi_sum,
    Row0112Part13.hi_sum,
    Row0112Part14.hi_sum,
    Row0112Part15.hi_sum,
    Row0112Part16.hi_sum,
    Row0112Part17.hi_sum,
    Row0112Part18.hi_sum,
    Row0112Part19.hi_sum,
    Row0112Part20.hi_sum,
    Row0112Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (111 : Fin 1000) = true := by
  have hlo : (rowAt (111 : Fin 1000).val).lo = 0xb95fbe3ddee3738697ca346891fcd798a2cce6dea1bf8a3988153b4baa7bb6d89800e45b6c64ea83e7b80db0433233846fbac1b71d5d47647a55e2f080a9ff8c01ccef7288e8bf469da8a25c176e7e3c22e4520b2ae706c187a64cd52237dbcf7d401cb2b9ad2fdcc3b47fc168e97cba6d9f98ec66149c7b469446908ce97f467558fabc622c8902cf0182539ef0ef3746c369e3ddbe284988433b061df24687c864d257c5dfb8553ba40eb15e811e61bbc4315d43d344cb30a8b87bef972468f2aec40e10c6aff77161c5a21c9a7b39021a3ca610623c76ec8f1ed2e271e3b511c0576379cb945347a4a2a49055a527de45d0905353b68d0b4c71521355356b07ab083ee66ac35f4e055bc28cb0a1bb795a21485c02464d1f453388542e343ae7b6b02616071396e8def675795c4f484f88334fdf537b0a00ef0d8e5b82178263c6f58b2056edf1adf348ce554a1af9a4a8825831d2400be240fa72ffda1647d0e7ff536ecba633e4fd6624509c3e4578f83535ae4d30fa7748913cdcad69cb7f7685d917e0e33a9a40731c7ca27ed392c7d3ee2e38ef8ed50461ab5389ce5d40ae704593cae6023cf6fb96f15eb01c52 := by decide +kernel
  have hden : bracketDen (focusAt (111 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb95fbe3ddee3738697ca346891fcd798a2cce6dea1bf8a3988153b4baa7bb6d89800e45b6c64ea83e7b80db0433233846fbac1b71d5d47647a55e2f080a9ff8c01ccef7288e8bf469da8a25c176e7e3c22e4520b2ae706c187a64cd52237dbcf7d401cb2b9ad2fdcc3b47fc168e97cba6d9f98ec66149c7b469446908ce97f467558fabc622c8902cf0182539ef0ef3746c369e3ddbe284988433b061df24687c864d257c5dfb8553ba40eb15e811e61bbc4315d43d344cb30a8b87bef972468f2aec40e10c6aff77161c5a21c9a7b39021a3ca610623c76ec8f1ed2e271e3b511c0576379cb945347a4a2a49055a527de45d0905353b68d0b4c71521355356b07ab083ee66ac35f4e055bc28cb0a1bb795a21485c02464d1f453388542e343ae7b6b02616071396e8def675795c4f484f88334fdf537b0a00ef0d8e5b82178263c6f58b2056edf1adf348ce554a1af9a4a8825831d2400be240fa72ffda1647d0e7ff536ecba633e4fd6624509c3e4578f83535ae4d30fa7748913cdcad69cb7f7685d917e0e33a9a40731c7ca27ed392c7d3ee2e38ef8ed50461ab5389ce5d40ae704593cae6023cf6fb96f15eb01c52 : ℤ) + 5 = 0xb95fbe3ddee3738697ca346891fcd798a2cce6dea1bf8a3988153b4baa7bb6d89800e45b6c64ea83e7b80db0433233846fbac1b71d5d47647a55e2f080a9ff8c01ccef7288e8bf469da8a25c176e7e3c22e4520b2ae706c187a64cd52237dbcf7d401cb2b9ad2fdcc3b47fc168e97cba6d9f98ec66149c7b469446908ce97f467558fabc622c8902cf0182539ef0ef3746c369e3ddbe284988433b061df24687c864d257c5dfb8553ba40eb15e811e61bbc4315d43d344cb30a8b87bef972468f2aec40e10c6aff77161c5a21c9a7b39021a3ca610623c76ec8f1ed2e271e3b511c0576379cb945347a4a2a49055a527de45d0905353b68d0b4c71521355356b07ab083ee66ac35f4e055bc28cb0a1bb795a21485c02464d1f453388542e343ae7b6b02616071396e8def675795c4f484f88334fdf537b0a00ef0d8e5b82178263c6f58b2056edf1adf348ce554a1af9a4a8825831d2400be240fa72ffda1647d0e7ff536ecba633e4fd6624509c3e4578f83535ae4d30fa7748913cdcad69cb7f7685d917e0e33a9a40731c7ca27ed392c7d3ee2e38ef8ed50461ab5389ce5d40ae704593cae6023cf6fb96f15eb01c57 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0112 :
    betaHardy (catalogLo (111 : Fin 1000)) * betaHardy (catalogHi (111 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
