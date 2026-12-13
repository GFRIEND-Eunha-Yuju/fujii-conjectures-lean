import Fujii.HardyHigh.Row0071Part00
import Fujii.HardyHigh.Row0071Part01
import Fujii.HardyHigh.Row0071Part02
import Fujii.HardyHigh.Row0071Part03
import Fujii.HardyHigh.Row0071Part04
import Fujii.HardyHigh.Row0071Part05
import Fujii.HardyHigh.Row0071Part06
import Fujii.HardyHigh.Row0071Part07
import Fujii.HardyHigh.Row0071Part08
import Fujii.HardyHigh.Row0071Part09
import Fujii.HardyHigh.Row0071Part10
import Fujii.HardyHigh.Row0071Part11
import Fujii.HardyHigh.Row0071Part12
import Fujii.HardyHigh.Row0071Part13
import Fujii.HardyHigh.Row0071Part14
import Fujii.HardyHigh.Row0071Part15
import Fujii.HardyHigh.Row0071Part16
import Fujii.HardyHigh.Row0071Part17
import Fujii.HardyHigh.Row0071Part18
import Fujii.HardyHigh.Row0071Part19
import Fujii.HardyHigh.Row0071Part20
import Fujii.HardyHigh.Row0071Part21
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
  ⟨highNodesPart00, Row0071Part00.lo⟩,
  ⟨highNodesPart01, Row0071Part01.lo⟩,
  ⟨highNodesPart02, Row0071Part02.lo⟩,
  ⟨highNodesPart03, Row0071Part03.lo⟩,
  ⟨highNodesPart04, Row0071Part04.lo⟩,
  ⟨highNodesPart05, Row0071Part05.lo⟩,
  ⟨highNodesPart06, Row0071Part06.lo⟩,
  ⟨highNodesPart07, Row0071Part07.lo⟩,
  ⟨highNodesPart08, Row0071Part08.lo⟩,
  ⟨highNodesPart09, Row0071Part09.lo⟩,
  ⟨highNodesPart10, Row0071Part10.lo⟩,
  ⟨highNodesPart11, Row0071Part11.lo⟩,
  ⟨highNodesPart12, Row0071Part12.lo⟩,
  ⟨highNodesPart13, Row0071Part13.lo⟩,
  ⟨highNodesPart14, Row0071Part14.lo⟩,
  ⟨highNodesPart15, Row0071Part15.lo⟩,
  ⟨highNodesPart16, Row0071Part16.lo⟩,
  ⟨highNodesPart17, Row0071Part17.lo⟩,
  ⟨highNodesPart18, Row0071Part18.lo⟩,
  ⟨highNodesPart19, Row0071Part19.lo⟩,
  ⟨highNodesPart20, Row0071Part20.lo⟩,
  ⟨highNodesPart21, Row0071Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x81e2b83661f4ba6cb752de7eca9c618f652bf06b8fed692d5245b42e78e1f592ff3df5b8dbd106fd5df08befff3f3d9c2e8b04ba49189319192e48acc1d7434f89d9b74d0e1860cf00858969d4452a133a54b08fc7fed23e6fa6cdbad24822d753cb92c27074a59f2dd50f05b9603e36f09d211718d0cf79b1015e1221618b536a90bd89a70dd14e313baee875099a43cfc7a7a53ec1160f3e69de87aec91cc0c458923ff7b9c4cd3712035c15dfdbcb14f43d2db3e16b8d2c4631029da050df3b66bab1dc31e1da7ea9e842f3fa2191361edf5796900d76b1c73e07816076e838d1c024573d94ca390cde0f54abc47131f4ee8f9fa3280b8a2aba9f66a11ebd152cf56ffada44f8bcd29bbbaf6062af4bbb3d9af387f79e63ebf2d5dadbfe20b29a9b738317f23d61d4d623960c5292a12967fabb7b5afd702072812b4917ee7b40bbcbe87a89420df1d4f40b5d8e26ca7027206c8b79da890cd17cc4bbf4dfd31cc26aff5bcc92102d56a6cc7ef505ba60c554d9c48d60226cd891b79fa0d1b38d52708de14a7bb4efa4faf3e73cf5448ebdf34841e97fe2110e0e92951fb1f2575ba2d5620706aa4dc7fe18ecc0e41b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0071Part00.lo_sum,
    Row0071Part01.lo_sum,
    Row0071Part02.lo_sum,
    Row0071Part03.lo_sum,
    Row0071Part04.lo_sum,
    Row0071Part05.lo_sum,
    Row0071Part06.lo_sum,
    Row0071Part07.lo_sum,
    Row0071Part08.lo_sum,
    Row0071Part09.lo_sum,
    Row0071Part10.lo_sum,
    Row0071Part11.lo_sum,
    Row0071Part12.lo_sum,
    Row0071Part13.lo_sum,
    Row0071Part14.lo_sum,
    Row0071Part15.lo_sum,
    Row0071Part16.lo_sum,
    Row0071Part17.lo_sum,
    Row0071Part18.lo_sum,
    Row0071Part19.lo_sum,
    Row0071Part20.lo_sum,
    Row0071Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0071Part00.hi⟩,
  ⟨highNodesPart01, Row0071Part01.hi⟩,
  ⟨highNodesPart02, Row0071Part02.hi⟩,
  ⟨highNodesPart03, Row0071Part03.hi⟩,
  ⟨highNodesPart04, Row0071Part04.hi⟩,
  ⟨highNodesPart05, Row0071Part05.hi⟩,
  ⟨highNodesPart06, Row0071Part06.hi⟩,
  ⟨highNodesPart07, Row0071Part07.hi⟩,
  ⟨highNodesPart08, Row0071Part08.hi⟩,
  ⟨highNodesPart09, Row0071Part09.hi⟩,
  ⟨highNodesPart10, Row0071Part10.hi⟩,
  ⟨highNodesPart11, Row0071Part11.hi⟩,
  ⟨highNodesPart12, Row0071Part12.hi⟩,
  ⟨highNodesPart13, Row0071Part13.hi⟩,
  ⟨highNodesPart14, Row0071Part14.hi⟩,
  ⟨highNodesPart15, Row0071Part15.hi⟩,
  ⟨highNodesPart16, Row0071Part16.hi⟩,
  ⟨highNodesPart17, Row0071Part17.hi⟩,
  ⟨highNodesPart18, Row0071Part18.hi⟩,
  ⟨highNodesPart19, Row0071Part19.hi⟩,
  ⟨highNodesPart20, Row0071Part20.hi⟩,
  ⟨highNodesPart21, Row0071Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x81e2b83661f4ba6cb752de7eca9c618f652bf06b8fed692d5245b42e78e1f592ff3df5b8dbd106fd5df08befff3f3d9c2e8b04ba49189319192e48acc1d7434f89d9b74d0e1860cf00858969d4452a133a54b08fc7fed23e6fa6cdbad24822d753cb92c27074a59f2dd50f05b9603e36f09d211718d0cf79b1015e1221618b536a90bd89a70dd14e313baee875099a43cfc7a7a53ec1160f3e69de87aec91cc0c458923ff7b9c4cd3712035c15dfdbcb14f43d2db3e16b8d2c4631029da050df3b66bab1dc31e1da7ea9e842f3fa2191361edf5796900d76b1c73e07816076e838d1c024573d94ca390cde0f54abc47131f4ee8f9fa3280b8a2aba9f66a11ebd152cf56ffada44f8bcd29bbbaf6062af4bbb3d9af387f79e63ebf2d5dadbfe20b29a9b738317f23d61d4d623960c5292a12967fabb7b5afd702072812b4917ee7b40bbcbe87a89420df1d4f40b5d8e26ca7027206c8b79da890cd17cc4bbf4dfd31cc26aff5bcc92102d56a6cc7ef505ba60c554d9c48d60226cd891b79fa0d1b38d52708de14a7bb4efa4faf3e73cf5448ebdf34841e97fe2110e0e92951fb1f2575ba2d5620706aa4dc7fe18ecc0e420 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0071Part00.hi_sum,
    Row0071Part01.hi_sum,
    Row0071Part02.hi_sum,
    Row0071Part03.hi_sum,
    Row0071Part04.hi_sum,
    Row0071Part05.hi_sum,
    Row0071Part06.hi_sum,
    Row0071Part07.hi_sum,
    Row0071Part08.hi_sum,
    Row0071Part09.hi_sum,
    Row0071Part10.hi_sum,
    Row0071Part11.hi_sum,
    Row0071Part12.hi_sum,
    Row0071Part13.hi_sum,
    Row0071Part14.hi_sum,
    Row0071Part15.hi_sum,
    Row0071Part16.hi_sum,
    Row0071Part17.hi_sum,
    Row0071Part18.hi_sum,
    Row0071Part19.hi_sum,
    Row0071Part20.hi_sum,
    Row0071Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (70 : Fin 1000) = true := by
  have hlo : (rowAt (70 : Fin 1000).val).lo = 0x81e2b83661f4ba6cb752de7eca9c618f652bf06b8fed692d5245b42e78e1f592ff3df5b8dbd106fd5df08befff3f3d9c2e8b04ba49189319192e48acc1d7434f89d9b74d0e1860cf00858969d4452a133a54b08fc7fed23e6fa6cdbad24822d753cb92c27074a59f2dd50f05b9603e36f09d211718d0cf79b1015e1221618b536a90bd89a70dd14e313baee875099a43cfc7a7a53ec1160f3e69de87aec91cc0c458923ff7b9c4cd3712035c15dfdbcb14f43d2db3e16b8d2c4631029da050df3b66bab1dc31e1da7ea9e842f3fa2191361edf5796900d76b1c73e07816076e838d1c024573d94ca390cde0f54abc47131f4ee8f9fa3280b8a2aba9f66a11ebd152cf56ffada44f8bcd29bbbaf6062af4bbb3d9af387f79e63ebf2d5dadbfe20b29a9b738317f23d61d4d623960c5292a12967fabb7b5afd702072812b4917ee7b40bbcbe87a89420df1d4f40b5d8e26ca7027206c8b79da890cd17cc4bbf4dfd31cc26aff5bcc92102d56a6cc7ef505ba60c554d9c48d60226cd891b79fa0d1b38d52708de14a7bb4efa4faf3e73cf5448ebdf34841e97fe2110e0e92951fb1f2575ba2d5620706aa4dc7fe18ecc0e41b := by decide +kernel
  have hden : bracketDen (focusAt (70 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x81e2b83661f4ba6cb752de7eca9c618f652bf06b8fed692d5245b42e78e1f592ff3df5b8dbd106fd5df08befff3f3d9c2e8b04ba49189319192e48acc1d7434f89d9b74d0e1860cf00858969d4452a133a54b08fc7fed23e6fa6cdbad24822d753cb92c27074a59f2dd50f05b9603e36f09d211718d0cf79b1015e1221618b536a90bd89a70dd14e313baee875099a43cfc7a7a53ec1160f3e69de87aec91cc0c458923ff7b9c4cd3712035c15dfdbcb14f43d2db3e16b8d2c4631029da050df3b66bab1dc31e1da7ea9e842f3fa2191361edf5796900d76b1c73e07816076e838d1c024573d94ca390cde0f54abc47131f4ee8f9fa3280b8a2aba9f66a11ebd152cf56ffada44f8bcd29bbbaf6062af4bbb3d9af387f79e63ebf2d5dadbfe20b29a9b738317f23d61d4d623960c5292a12967fabb7b5afd702072812b4917ee7b40bbcbe87a89420df1d4f40b5d8e26ca7027206c8b79da890cd17cc4bbf4dfd31cc26aff5bcc92102d56a6cc7ef505ba60c554d9c48d60226cd891b79fa0d1b38d52708de14a7bb4efa4faf3e73cf5448ebdf34841e97fe2110e0e92951fb1f2575ba2d5620706aa4dc7fe18ecc0e41b : ℤ) + 5 = 0x81e2b83661f4ba6cb752de7eca9c618f652bf06b8fed692d5245b42e78e1f592ff3df5b8dbd106fd5df08befff3f3d9c2e8b04ba49189319192e48acc1d7434f89d9b74d0e1860cf00858969d4452a133a54b08fc7fed23e6fa6cdbad24822d753cb92c27074a59f2dd50f05b9603e36f09d211718d0cf79b1015e1221618b536a90bd89a70dd14e313baee875099a43cfc7a7a53ec1160f3e69de87aec91cc0c458923ff7b9c4cd3712035c15dfdbcb14f43d2db3e16b8d2c4631029da050df3b66bab1dc31e1da7ea9e842f3fa2191361edf5796900d76b1c73e07816076e838d1c024573d94ca390cde0f54abc47131f4ee8f9fa3280b8a2aba9f66a11ebd152cf56ffada44f8bcd29bbbaf6062af4bbb3d9af387f79e63ebf2d5dadbfe20b29a9b738317f23d61d4d623960c5292a12967fabb7b5afd702072812b4917ee7b40bbcbe87a89420df1d4f40b5d8e26ca7027206c8b79da890cd17cc4bbf4dfd31cc26aff5bcc92102d56a6cc7ef505ba60c554d9c48d60226cd891b79fa0d1b38d52708de14a7bb4efa4faf3e73cf5448ebdf34841e97fe2110e0e92951fb1f2575ba2d5620706aa4dc7fe18ecc0e420 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0071 :
    betaHardy (catalogLo (70 : Fin 1000)) * betaHardy (catalogHi (70 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
