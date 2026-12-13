import Fujii.HardyHigh.Row0108Part00
import Fujii.HardyHigh.Row0108Part01
import Fujii.HardyHigh.Row0108Part02
import Fujii.HardyHigh.Row0108Part03
import Fujii.HardyHigh.Row0108Part04
import Fujii.HardyHigh.Row0108Part05
import Fujii.HardyHigh.Row0108Part06
import Fujii.HardyHigh.Row0108Part07
import Fujii.HardyHigh.Row0108Part08
import Fujii.HardyHigh.Row0108Part09
import Fujii.HardyHigh.Row0108Part10
import Fujii.HardyHigh.Row0108Part11
import Fujii.HardyHigh.Row0108Part12
import Fujii.HardyHigh.Row0108Part13
import Fujii.HardyHigh.Row0108Part14
import Fujii.HardyHigh.Row0108Part15
import Fujii.HardyHigh.Row0108Part16
import Fujii.HardyHigh.Row0108Part17
import Fujii.HardyHigh.Row0108Part18
import Fujii.HardyHigh.Row0108Part19
import Fujii.HardyHigh.Row0108Part20
import Fujii.HardyHigh.Row0108Part21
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
  ⟨highNodesPart00, Row0108Part00.lo⟩,
  ⟨highNodesPart01, Row0108Part01.lo⟩,
  ⟨highNodesPart02, Row0108Part02.lo⟩,
  ⟨highNodesPart03, Row0108Part03.lo⟩,
  ⟨highNodesPart04, Row0108Part04.lo⟩,
  ⟨highNodesPart05, Row0108Part05.lo⟩,
  ⟨highNodesPart06, Row0108Part06.lo⟩,
  ⟨highNodesPart07, Row0108Part07.lo⟩,
  ⟨highNodesPart08, Row0108Part08.lo⟩,
  ⟨highNodesPart09, Row0108Part09.lo⟩,
  ⟨highNodesPart10, Row0108Part10.lo⟩,
  ⟨highNodesPart11, Row0108Part11.lo⟩,
  ⟨highNodesPart12, Row0108Part12.lo⟩,
  ⟨highNodesPart13, Row0108Part13.lo⟩,
  ⟨highNodesPart14, Row0108Part14.lo⟩,
  ⟨highNodesPart15, Row0108Part15.lo⟩,
  ⟨highNodesPart16, Row0108Part16.lo⟩,
  ⟨highNodesPart17, Row0108Part17.lo⟩,
  ⟨highNodesPart18, Row0108Part18.lo⟩,
  ⟨highNodesPart19, Row0108Part19.lo⟩,
  ⟨highNodesPart20, Row0108Part20.lo⟩,
  ⟨highNodesPart21, Row0108Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb491be534e13138b64ce558797b7161d4453d4e25fdf4d99c45f7de0a6c4e0115ba53cb37c5080fd219e4f8a5363f555027a71526d837fcc8ddca516ffce21dce329b19b3ac18fdf618ac04f5159236b24ecf1c5ab074e859baab766528a12ea7684d153276d8d65ab61466c573295f689e2b6d7f51b9d2de8beb9bca008cb24c74d7bf890c14c6cdc77792bc3d48fe5bd1a7c29c20a0669218c4dbeecfc166f0799e252a884223fd938938de44513f8a481fbe69e3746d9ece483764ad7f09f4845d179906706e0a72c226fabf582b2c80c20bde18a1e8767a96f4db192ace717142a6e672bfb7de9a1556213460a0ceb528b2e905767f35c66beb3744edc096127079c75a60a7a8fe478eed2516a0a5698e36db2641ea87ebaa46c4008b41ea4cbfc262821ba4ff2576d818e437feee2ae37f048f107796857e9d1ac588aa094059019ba09977ee4149a1d844c7ac5028245e6e399536748926473db9a24e37ea6d8669eef497f647fea6755f4d502c0fc808fe7416a7e8d1470973451071cd4889ec78b333daa4a83d8774731a86fdd6bd18395e8743ee177341d2ae2fe0f0fb902fb97e4b5475d1a38c94a5b82eb2a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0108Part00.lo_sum,
    Row0108Part01.lo_sum,
    Row0108Part02.lo_sum,
    Row0108Part03.lo_sum,
    Row0108Part04.lo_sum,
    Row0108Part05.lo_sum,
    Row0108Part06.lo_sum,
    Row0108Part07.lo_sum,
    Row0108Part08.lo_sum,
    Row0108Part09.lo_sum,
    Row0108Part10.lo_sum,
    Row0108Part11.lo_sum,
    Row0108Part12.lo_sum,
    Row0108Part13.lo_sum,
    Row0108Part14.lo_sum,
    Row0108Part15.lo_sum,
    Row0108Part16.lo_sum,
    Row0108Part17.lo_sum,
    Row0108Part18.lo_sum,
    Row0108Part19.lo_sum,
    Row0108Part20.lo_sum,
    Row0108Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0108Part00.hi⟩,
  ⟨highNodesPart01, Row0108Part01.hi⟩,
  ⟨highNodesPart02, Row0108Part02.hi⟩,
  ⟨highNodesPart03, Row0108Part03.hi⟩,
  ⟨highNodesPart04, Row0108Part04.hi⟩,
  ⟨highNodesPart05, Row0108Part05.hi⟩,
  ⟨highNodesPart06, Row0108Part06.hi⟩,
  ⟨highNodesPart07, Row0108Part07.hi⟩,
  ⟨highNodesPart08, Row0108Part08.hi⟩,
  ⟨highNodesPart09, Row0108Part09.hi⟩,
  ⟨highNodesPart10, Row0108Part10.hi⟩,
  ⟨highNodesPart11, Row0108Part11.hi⟩,
  ⟨highNodesPart12, Row0108Part12.hi⟩,
  ⟨highNodesPart13, Row0108Part13.hi⟩,
  ⟨highNodesPart14, Row0108Part14.hi⟩,
  ⟨highNodesPart15, Row0108Part15.hi⟩,
  ⟨highNodesPart16, Row0108Part16.hi⟩,
  ⟨highNodesPart17, Row0108Part17.hi⟩,
  ⟨highNodesPart18, Row0108Part18.hi⟩,
  ⟨highNodesPart19, Row0108Part19.hi⟩,
  ⟨highNodesPart20, Row0108Part20.hi⟩,
  ⟨highNodesPart21, Row0108Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb491be534e13138b64ce558797b7161d4453d4e25fdf4d99c45f7de0a6c4e0115ba53cb37c5080fd219e4f8a5363f555027a71526d837fcc8ddca516ffce21dce329b19b3ac18fdf618ac04f5159236b24ecf1c5ab074e859baab766528a12ea7684d153276d8d65ab61466c573295f689e2b6d7f51b9d2de8beb9bca008cb24c74d7bf890c14c6cdc77792bc3d48fe5bd1a7c29c20a0669218c4dbeecfc166f0799e252a884223fd938938de44513f8a481fbe69e3746d9ece483764ad7f09f4845d179906706e0a72c226fabf582b2c80c20bde18a1e8767a96f4db192ace717142a6e672bfb7de9a1556213460a0ceb528b2e905767f35c66beb3744edc096127079c75a60a7a8fe478eed2516a0a5698e36db2641ea87ebaa46c4008b41ea4cbfc262821ba4ff2576d818e437feee2ae37f048f107796857e9d1ac588aa094059019ba09977ee4149a1d844c7ac5028245e6e399536748926473db9a24e37ea6d8669eef497f647fea6755f4d502c0fc808fe7416a7e8d1470973451071cd4889ec78b333daa4a83d8774731a86fdd6bd18395e8743ee177341d2ae2fe0f0fb902fb97e4b5475d1a38c94a5b82eb2f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0108Part00.hi_sum,
    Row0108Part01.hi_sum,
    Row0108Part02.hi_sum,
    Row0108Part03.hi_sum,
    Row0108Part04.hi_sum,
    Row0108Part05.hi_sum,
    Row0108Part06.hi_sum,
    Row0108Part07.hi_sum,
    Row0108Part08.hi_sum,
    Row0108Part09.hi_sum,
    Row0108Part10.hi_sum,
    Row0108Part11.hi_sum,
    Row0108Part12.hi_sum,
    Row0108Part13.hi_sum,
    Row0108Part14.hi_sum,
    Row0108Part15.hi_sum,
    Row0108Part16.hi_sum,
    Row0108Part17.hi_sum,
    Row0108Part18.hi_sum,
    Row0108Part19.hi_sum,
    Row0108Part20.hi_sum,
    Row0108Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (107 : Fin 1000) = true := by
  have hlo : (rowAt (107 : Fin 1000).val).lo = 0xb491be534e13138b64ce558797b7161d4453d4e25fdf4d99c45f7de0a6c4e0115ba53cb37c5080fd219e4f8a5363f555027a71526d837fcc8ddca516ffce21dce329b19b3ac18fdf618ac04f5159236b24ecf1c5ab074e859baab766528a12ea7684d153276d8d65ab61466c573295f689e2b6d7f51b9d2de8beb9bca008cb24c74d7bf890c14c6cdc77792bc3d48fe5bd1a7c29c20a0669218c4dbeecfc166f0799e252a884223fd938938de44513f8a481fbe69e3746d9ece483764ad7f09f4845d179906706e0a72c226fabf582b2c80c20bde18a1e8767a96f4db192ace717142a6e672bfb7de9a1556213460a0ceb528b2e905767f35c66beb3744edc096127079c75a60a7a8fe478eed2516a0a5698e36db2641ea87ebaa46c4008b41ea4cbfc262821ba4ff2576d818e437feee2ae37f048f107796857e9d1ac588aa094059019ba09977ee4149a1d844c7ac5028245e6e399536748926473db9a24e37ea6d8669eef497f647fea6755f4d502c0fc808fe7416a7e8d1470973451071cd4889ec78b333daa4a83d8774731a86fdd6bd18395e8743ee177341d2ae2fe0f0fb902fb97e4b5475d1a38c94a5b82eb2a := by decide +kernel
  have hden : bracketDen (focusAt (107 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb491be534e13138b64ce558797b7161d4453d4e25fdf4d99c45f7de0a6c4e0115ba53cb37c5080fd219e4f8a5363f555027a71526d837fcc8ddca516ffce21dce329b19b3ac18fdf618ac04f5159236b24ecf1c5ab074e859baab766528a12ea7684d153276d8d65ab61466c573295f689e2b6d7f51b9d2de8beb9bca008cb24c74d7bf890c14c6cdc77792bc3d48fe5bd1a7c29c20a0669218c4dbeecfc166f0799e252a884223fd938938de44513f8a481fbe69e3746d9ece483764ad7f09f4845d179906706e0a72c226fabf582b2c80c20bde18a1e8767a96f4db192ace717142a6e672bfb7de9a1556213460a0ceb528b2e905767f35c66beb3744edc096127079c75a60a7a8fe478eed2516a0a5698e36db2641ea87ebaa46c4008b41ea4cbfc262821ba4ff2576d818e437feee2ae37f048f107796857e9d1ac588aa094059019ba09977ee4149a1d844c7ac5028245e6e399536748926473db9a24e37ea6d8669eef497f647fea6755f4d502c0fc808fe7416a7e8d1470973451071cd4889ec78b333daa4a83d8774731a86fdd6bd18395e8743ee177341d2ae2fe0f0fb902fb97e4b5475d1a38c94a5b82eb2a : ℤ) + 5 = 0xb491be534e13138b64ce558797b7161d4453d4e25fdf4d99c45f7de0a6c4e0115ba53cb37c5080fd219e4f8a5363f555027a71526d837fcc8ddca516ffce21dce329b19b3ac18fdf618ac04f5159236b24ecf1c5ab074e859baab766528a12ea7684d153276d8d65ab61466c573295f689e2b6d7f51b9d2de8beb9bca008cb24c74d7bf890c14c6cdc77792bc3d48fe5bd1a7c29c20a0669218c4dbeecfc166f0799e252a884223fd938938de44513f8a481fbe69e3746d9ece483764ad7f09f4845d179906706e0a72c226fabf582b2c80c20bde18a1e8767a96f4db192ace717142a6e672bfb7de9a1556213460a0ceb528b2e905767f35c66beb3744edc096127079c75a60a7a8fe478eed2516a0a5698e36db2641ea87ebaa46c4008b41ea4cbfc262821ba4ff2576d818e437feee2ae37f048f107796857e9d1ac588aa094059019ba09977ee4149a1d844c7ac5028245e6e399536748926473db9a24e37ea6d8669eef497f647fea6755f4d502c0fc808fe7416a7e8d1470973451071cd4889ec78b333daa4a83d8774731a86fdd6bd18395e8743ee177341d2ae2fe0f0fb902fb97e4b5475d1a38c94a5b82eb2f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0108 :
    betaHardy (catalogLo (107 : Fin 1000)) * betaHardy (catalogHi (107 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
