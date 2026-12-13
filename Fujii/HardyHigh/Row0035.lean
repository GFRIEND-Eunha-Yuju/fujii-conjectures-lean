import Fujii.HardyHigh.Row0035Part00
import Fujii.HardyHigh.Row0035Part01
import Fujii.HardyHigh.Row0035Part02
import Fujii.HardyHigh.Row0035Part03
import Fujii.HardyHigh.Row0035Part04
import Fujii.HardyHigh.Row0035Part05
import Fujii.HardyHigh.Row0035Part06
import Fujii.HardyHigh.Row0035Part07
import Fujii.HardyHigh.Row0035Part08
import Fujii.HardyHigh.Row0035Part09
import Fujii.HardyHigh.Row0035Part10
import Fujii.HardyHigh.Row0035Part11
import Fujii.HardyHigh.Row0035Part12
import Fujii.HardyHigh.Row0035Part13
import Fujii.HardyHigh.Row0035Part14
import Fujii.HardyHigh.Row0035Part15
import Fujii.HardyHigh.Row0035Part16
import Fujii.HardyHigh.Row0035Part17
import Fujii.HardyHigh.Row0035Part18
import Fujii.HardyHigh.Row0035Part19
import Fujii.HardyHigh.Row0035Part20
import Fujii.HardyHigh.Row0035Part21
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
  ⟨highNodesPart00, Row0035Part00.lo⟩,
  ⟨highNodesPart01, Row0035Part01.lo⟩,
  ⟨highNodesPart02, Row0035Part02.lo⟩,
  ⟨highNodesPart03, Row0035Part03.lo⟩,
  ⟨highNodesPart04, Row0035Part04.lo⟩,
  ⟨highNodesPart05, Row0035Part05.lo⟩,
  ⟨highNodesPart06, Row0035Part06.lo⟩,
  ⟨highNodesPart07, Row0035Part07.lo⟩,
  ⟨highNodesPart08, Row0035Part08.lo⟩,
  ⟨highNodesPart09, Row0035Part09.lo⟩,
  ⟨highNodesPart10, Row0035Part10.lo⟩,
  ⟨highNodesPart11, Row0035Part11.lo⟩,
  ⟨highNodesPart12, Row0035Part12.lo⟩,
  ⟨highNodesPart13, Row0035Part13.lo⟩,
  ⟨highNodesPart14, Row0035Part14.lo⟩,
  ⟨highNodesPart15, Row0035Part15.lo⟩,
  ⟨highNodesPart16, Row0035Part16.lo⟩,
  ⟨highNodesPart17, Row0035Part17.lo⟩,
  ⟨highNodesPart18, Row0035Part18.lo⟩,
  ⟨highNodesPart19, Row0035Part19.lo⟩,
  ⟨highNodesPart20, Row0035Part20.lo⟩,
  ⟨highNodesPart21, Row0035Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x4b24a39ecb1329c08512de91c6b2dcda051b0e5d66ca6d0fd94d2ef4da425b5f2b5e76074065ef546258ce876a4c938911765e5c6527fb9a7ee0f3ca1252ec9b19fe187fe125e68546e6f36feed60504a8dd8465b4ac67d044692dd55df6db0eeca8ed931e0db1359904df6a3294d1eea3aac89d9a1036948d42f0e5b0962354257c62d5b48a40d0421e1ac0184e45847c7770b345fb0c773f8ca60a47af94d65f3e5915f0f860af43bc51f1da88fba2ac51ea41d7b5f82e47fd6e0abf3f0c4ac34b6a5692398ce146d589ad506032947739f62e9863b5e15b7d3b25db10841a4a06976a62b5dc76208a1e1c0a18a909282e060bb5defa78c6cf2401c4c7ae733a7ec55ca95da0746c583a00fe8d7f726da4d3e52d80050f85a8ed106dc6d460ee3b137d26d0a5c81a1454bdd06b28a295f80f16cb024d3ff43852e5c715ddf935f5f6679fdafac5895f85854edca5b84f8e88d40cab1d4793abaaeb4b96765e055a58c077e68619f375538e96950116dd025482a1089b24248fc40e8ba54b9d757192be6fa2a01a9c3d61e40a6155a4ca00693bcdc6b36617a4b5c9a7352e3e304d88be467bedd0bea13112b65613fb92 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0035Part00.lo_sum,
    Row0035Part01.lo_sum,
    Row0035Part02.lo_sum,
    Row0035Part03.lo_sum,
    Row0035Part04.lo_sum,
    Row0035Part05.lo_sum,
    Row0035Part06.lo_sum,
    Row0035Part07.lo_sum,
    Row0035Part08.lo_sum,
    Row0035Part09.lo_sum,
    Row0035Part10.lo_sum,
    Row0035Part11.lo_sum,
    Row0035Part12.lo_sum,
    Row0035Part13.lo_sum,
    Row0035Part14.lo_sum,
    Row0035Part15.lo_sum,
    Row0035Part16.lo_sum,
    Row0035Part17.lo_sum,
    Row0035Part18.lo_sum,
    Row0035Part19.lo_sum,
    Row0035Part20.lo_sum,
    Row0035Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0035Part00.hi⟩,
  ⟨highNodesPart01, Row0035Part01.hi⟩,
  ⟨highNodesPart02, Row0035Part02.hi⟩,
  ⟨highNodesPart03, Row0035Part03.hi⟩,
  ⟨highNodesPart04, Row0035Part04.hi⟩,
  ⟨highNodesPart05, Row0035Part05.hi⟩,
  ⟨highNodesPart06, Row0035Part06.hi⟩,
  ⟨highNodesPart07, Row0035Part07.hi⟩,
  ⟨highNodesPart08, Row0035Part08.hi⟩,
  ⟨highNodesPart09, Row0035Part09.hi⟩,
  ⟨highNodesPart10, Row0035Part10.hi⟩,
  ⟨highNodesPart11, Row0035Part11.hi⟩,
  ⟨highNodesPart12, Row0035Part12.hi⟩,
  ⟨highNodesPart13, Row0035Part13.hi⟩,
  ⟨highNodesPart14, Row0035Part14.hi⟩,
  ⟨highNodesPart15, Row0035Part15.hi⟩,
  ⟨highNodesPart16, Row0035Part16.hi⟩,
  ⟨highNodesPart17, Row0035Part17.hi⟩,
  ⟨highNodesPart18, Row0035Part18.hi⟩,
  ⟨highNodesPart19, Row0035Part19.hi⟩,
  ⟨highNodesPart20, Row0035Part20.hi⟩,
  ⟨highNodesPart21, Row0035Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x4b24a39ecb1329c08512de91c6b2dcda051b0e5d66ca6d0fd94d2ef4da425b5f2b5e76074065ef546258ce876a4c938911765e5c6527fb9a7ee0f3ca1252ec9b19fe187fe125e68546e6f36feed60504a8dd8465b4ac67d044692dd55df6db0eeca8ed931e0db1359904df6a3294d1eea3aac89d9a1036948d42f0e5b0962354257c62d5b48a40d0421e1ac0184e45847c7770b345fb0c773f8ca60a47af94d65f3e5915f0f860af43bc51f1da88fba2ac51ea41d7b5f82e47fd6e0abf3f0c4ac34b6a5692398ce146d589ad506032947739f62e9863b5e15b7d3b25db10841a4a06976a62b5dc76208a1e1c0a18a909282e060bb5defa78c6cf2401c4c7ae733a7ec55ca95da0746c583a00fe8d7f726da4d3e52d80050f85a8ed106dc6d460ee3b137d26d0a5c81a1454bdd06b28a295f80f16cb024d3ff43852e5c715ddf935f5f6679fdafac5895f85854edca5b84f8e88d40cab1d4793abaaeb4b96765e055a58c077e68619f375538e96950116dd025482a1089b24248fc40e8ba54b9d757192be6fa2a01a9c3d61e40a6155a4ca00693bcdc6b36617a4b5c9a7352e3e304d88be467bedd0bea13112b65613fb97 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0035Part00.hi_sum,
    Row0035Part01.hi_sum,
    Row0035Part02.hi_sum,
    Row0035Part03.hi_sum,
    Row0035Part04.hi_sum,
    Row0035Part05.hi_sum,
    Row0035Part06.hi_sum,
    Row0035Part07.hi_sum,
    Row0035Part08.hi_sum,
    Row0035Part09.hi_sum,
    Row0035Part10.hi_sum,
    Row0035Part11.hi_sum,
    Row0035Part12.hi_sum,
    Row0035Part13.hi_sum,
    Row0035Part14.hi_sum,
    Row0035Part15.hi_sum,
    Row0035Part16.hi_sum,
    Row0035Part17.hi_sum,
    Row0035Part18.hi_sum,
    Row0035Part19.hi_sum,
    Row0035Part20.hi_sum,
    Row0035Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (34 : Fin 1000) = true := by
  have hlo : (rowAt (34 : Fin 1000).val).lo = 0x4b24a39ecb1329c08512de91c6b2dcda051b0e5d66ca6d0fd94d2ef4da425b5f2b5e76074065ef546258ce876a4c938911765e5c6527fb9a7ee0f3ca1252ec9b19fe187fe125e68546e6f36feed60504a8dd8465b4ac67d044692dd55df6db0eeca8ed931e0db1359904df6a3294d1eea3aac89d9a1036948d42f0e5b0962354257c62d5b48a40d0421e1ac0184e45847c7770b345fb0c773f8ca60a47af94d65f3e5915f0f860af43bc51f1da88fba2ac51ea41d7b5f82e47fd6e0abf3f0c4ac34b6a5692398ce146d589ad506032947739f62e9863b5e15b7d3b25db10841a4a06976a62b5dc76208a1e1c0a18a909282e060bb5defa78c6cf2401c4c7ae733a7ec55ca95da0746c583a00fe8d7f726da4d3e52d80050f85a8ed106dc6d460ee3b137d26d0a5c81a1454bdd06b28a295f80f16cb024d3ff43852e5c715ddf935f5f6679fdafac5895f85854edca5b84f8e88d40cab1d4793abaaeb4b96765e055a58c077e68619f375538e96950116dd025482a1089b24248fc40e8ba54b9d757192be6fa2a01a9c3d61e40a6155a4ca00693bcdc6b36617a4b5c9a7352e3e304d88be467bedd0bea13112b65613fb92 := by decide +kernel
  have hden : bracketDen (focusAt (34 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x4b24a39ecb1329c08512de91c6b2dcda051b0e5d66ca6d0fd94d2ef4da425b5f2b5e76074065ef546258ce876a4c938911765e5c6527fb9a7ee0f3ca1252ec9b19fe187fe125e68546e6f36feed60504a8dd8465b4ac67d044692dd55df6db0eeca8ed931e0db1359904df6a3294d1eea3aac89d9a1036948d42f0e5b0962354257c62d5b48a40d0421e1ac0184e45847c7770b345fb0c773f8ca60a47af94d65f3e5915f0f860af43bc51f1da88fba2ac51ea41d7b5f82e47fd6e0abf3f0c4ac34b6a5692398ce146d589ad506032947739f62e9863b5e15b7d3b25db10841a4a06976a62b5dc76208a1e1c0a18a909282e060bb5defa78c6cf2401c4c7ae733a7ec55ca95da0746c583a00fe8d7f726da4d3e52d80050f85a8ed106dc6d460ee3b137d26d0a5c81a1454bdd06b28a295f80f16cb024d3ff43852e5c715ddf935f5f6679fdafac5895f85854edca5b84f8e88d40cab1d4793abaaeb4b96765e055a58c077e68619f375538e96950116dd025482a1089b24248fc40e8ba54b9d757192be6fa2a01a9c3d61e40a6155a4ca00693bcdc6b36617a4b5c9a7352e3e304d88be467bedd0bea13112b65613fb92 : ℤ) + 5 = 0x4b24a39ecb1329c08512de91c6b2dcda051b0e5d66ca6d0fd94d2ef4da425b5f2b5e76074065ef546258ce876a4c938911765e5c6527fb9a7ee0f3ca1252ec9b19fe187fe125e68546e6f36feed60504a8dd8465b4ac67d044692dd55df6db0eeca8ed931e0db1359904df6a3294d1eea3aac89d9a1036948d42f0e5b0962354257c62d5b48a40d0421e1ac0184e45847c7770b345fb0c773f8ca60a47af94d65f3e5915f0f860af43bc51f1da88fba2ac51ea41d7b5f82e47fd6e0abf3f0c4ac34b6a5692398ce146d589ad506032947739f62e9863b5e15b7d3b25db10841a4a06976a62b5dc76208a1e1c0a18a909282e060bb5defa78c6cf2401c4c7ae733a7ec55ca95da0746c583a00fe8d7f726da4d3e52d80050f85a8ed106dc6d460ee3b137d26d0a5c81a1454bdd06b28a295f80f16cb024d3ff43852e5c715ddf935f5f6679fdafac5895f85854edca5b84f8e88d40cab1d4793abaaeb4b96765e055a58c077e68619f375538e96950116dd025482a1089b24248fc40e8ba54b9d757192be6fa2a01a9c3d61e40a6155a4ca00693bcdc6b36617a4b5c9a7352e3e304d88be467bedd0bea13112b65613fb97 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0035 :
    betaHardy (catalogLo (34 : Fin 1000)) * betaHardy (catalogHi (34 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
