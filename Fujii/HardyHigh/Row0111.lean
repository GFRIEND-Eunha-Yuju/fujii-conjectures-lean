import Fujii.HardyHigh.Row0111Part00
import Fujii.HardyHigh.Row0111Part01
import Fujii.HardyHigh.Row0111Part02
import Fujii.HardyHigh.Row0111Part03
import Fujii.HardyHigh.Row0111Part04
import Fujii.HardyHigh.Row0111Part05
import Fujii.HardyHigh.Row0111Part06
import Fujii.HardyHigh.Row0111Part07
import Fujii.HardyHigh.Row0111Part08
import Fujii.HardyHigh.Row0111Part09
import Fujii.HardyHigh.Row0111Part10
import Fujii.HardyHigh.Row0111Part11
import Fujii.HardyHigh.Row0111Part12
import Fujii.HardyHigh.Row0111Part13
import Fujii.HardyHigh.Row0111Part14
import Fujii.HardyHigh.Row0111Part15
import Fujii.HardyHigh.Row0111Part16
import Fujii.HardyHigh.Row0111Part17
import Fujii.HardyHigh.Row0111Part18
import Fujii.HardyHigh.Row0111Part19
import Fujii.HardyHigh.Row0111Part20
import Fujii.HardyHigh.Row0111Part21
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
  ⟨highNodesPart00, Row0111Part00.lo⟩,
  ⟨highNodesPart01, Row0111Part01.lo⟩,
  ⟨highNodesPart02, Row0111Part02.lo⟩,
  ⟨highNodesPart03, Row0111Part03.lo⟩,
  ⟨highNodesPart04, Row0111Part04.lo⟩,
  ⟨highNodesPart05, Row0111Part05.lo⟩,
  ⟨highNodesPart06, Row0111Part06.lo⟩,
  ⟨highNodesPart07, Row0111Part07.lo⟩,
  ⟨highNodesPart08, Row0111Part08.lo⟩,
  ⟨highNodesPart09, Row0111Part09.lo⟩,
  ⟨highNodesPart10, Row0111Part10.lo⟩,
  ⟨highNodesPart11, Row0111Part11.lo⟩,
  ⟨highNodesPart12, Row0111Part12.lo⟩,
  ⟨highNodesPart13, Row0111Part13.lo⟩,
  ⟨highNodesPart14, Row0111Part14.lo⟩,
  ⟨highNodesPart15, Row0111Part15.lo⟩,
  ⟨highNodesPart16, Row0111Part16.lo⟩,
  ⟨highNodesPart17, Row0111Part17.lo⟩,
  ⟨highNodesPart18, Row0111Part18.lo⟩,
  ⟨highNodesPart19, Row0111Part19.lo⟩,
  ⟨highNodesPart20, Row0111Part20.lo⟩,
  ⟨highNodesPart21, Row0111Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb81d72c302303caaae8975beb78cdb02fea1a73b466a02c4e9d94789bf9ca4a5573dd85aee637e5f242640788fe65f89e11a95cc47cfa1c99518bff9c506695c202b8c3b8a47b87d86c0f61c76daef30ffaf288dcb5042797dffb35d4283c405d59b3fe5286ba2a8e583ca2fb6412253fcb7bc4e1bf3c58e05da2b1138a821a064b04357aa010acd0ca9bca969a7c50dbb9668eca8328aa819f1d79d1524f92b26dbf55787b4d19173a6966be858530ea37a9637bebc21c4148936de0cb3b75a1e65bb8c31612317c49c49eab59bc77374bf8e99f881289242c895e263414aca44e51d4de8c88662fcbc5e61f97cb46d443b331b2d0631dc3538849591f315b655ae240a0c7921cfa3f19850b55c13ea9b229a9b71b0f42101dfed1705a6d5591a223809085ce5c4ad3d95544120a83b9193507f4dac6ed69337cccf9d0604e4e4cc38eb55ea75bfcad7fc69f71649923742861bf5c27da52e3b9d83ffc344d63c87e675eb0845ac6221ca5498ef02b7e3efec964c24d63ef84fee69cb19ac58c7b48229dc1607b845798ab74495ed64c0baf62c632b57686692a6b29f3f84486d160211ebf3ee20e5556693071c43ae9d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0111Part00.lo_sum,
    Row0111Part01.lo_sum,
    Row0111Part02.lo_sum,
    Row0111Part03.lo_sum,
    Row0111Part04.lo_sum,
    Row0111Part05.lo_sum,
    Row0111Part06.lo_sum,
    Row0111Part07.lo_sum,
    Row0111Part08.lo_sum,
    Row0111Part09.lo_sum,
    Row0111Part10.lo_sum,
    Row0111Part11.lo_sum,
    Row0111Part12.lo_sum,
    Row0111Part13.lo_sum,
    Row0111Part14.lo_sum,
    Row0111Part15.lo_sum,
    Row0111Part16.lo_sum,
    Row0111Part17.lo_sum,
    Row0111Part18.lo_sum,
    Row0111Part19.lo_sum,
    Row0111Part20.lo_sum,
    Row0111Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0111Part00.hi⟩,
  ⟨highNodesPart01, Row0111Part01.hi⟩,
  ⟨highNodesPart02, Row0111Part02.hi⟩,
  ⟨highNodesPart03, Row0111Part03.hi⟩,
  ⟨highNodesPart04, Row0111Part04.hi⟩,
  ⟨highNodesPart05, Row0111Part05.hi⟩,
  ⟨highNodesPart06, Row0111Part06.hi⟩,
  ⟨highNodesPart07, Row0111Part07.hi⟩,
  ⟨highNodesPart08, Row0111Part08.hi⟩,
  ⟨highNodesPart09, Row0111Part09.hi⟩,
  ⟨highNodesPart10, Row0111Part10.hi⟩,
  ⟨highNodesPart11, Row0111Part11.hi⟩,
  ⟨highNodesPart12, Row0111Part12.hi⟩,
  ⟨highNodesPart13, Row0111Part13.hi⟩,
  ⟨highNodesPart14, Row0111Part14.hi⟩,
  ⟨highNodesPart15, Row0111Part15.hi⟩,
  ⟨highNodesPart16, Row0111Part16.hi⟩,
  ⟨highNodesPart17, Row0111Part17.hi⟩,
  ⟨highNodesPart18, Row0111Part18.hi⟩,
  ⟨highNodesPart19, Row0111Part19.hi⟩,
  ⟨highNodesPart20, Row0111Part20.hi⟩,
  ⟨highNodesPart21, Row0111Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb81d72c302303caaae8975beb78cdb02fea1a73b466a02c4e9d94789bf9ca4a5573dd85aee637e5f242640788fe65f89e11a95cc47cfa1c99518bff9c506695c202b8c3b8a47b87d86c0f61c76daef30ffaf288dcb5042797dffb35d4283c405d59b3fe5286ba2a8e583ca2fb6412253fcb7bc4e1bf3c58e05da2b1138a821a064b04357aa010acd0ca9bca969a7c50dbb9668eca8328aa819f1d79d1524f92b26dbf55787b4d19173a6966be858530ea37a9637bebc21c4148936de0cb3b75a1e65bb8c31612317c49c49eab59bc77374bf8e99f881289242c895e263414aca44e51d4de8c88662fcbc5e61f97cb46d443b331b2d0631dc3538849591f315b655ae240a0c7921cfa3f19850b55c13ea9b229a9b71b0f42101dfed1705a6d5591a223809085ce5c4ad3d95544120a83b9193507f4dac6ed69337cccf9d0604e4e4cc38eb55ea75bfcad7fc69f71649923742861bf5c27da52e3b9d83ffc344d63c87e675eb0845ac6221ca5498ef02b7e3efec964c24d63ef84fee69cb19ac58c7b48229dc1607b845798ab74495ed64c0baf62c632b57686692a6b29f3f84486d160211ebf3ee20e5556693071c43aea2 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0111Part00.hi_sum,
    Row0111Part01.hi_sum,
    Row0111Part02.hi_sum,
    Row0111Part03.hi_sum,
    Row0111Part04.hi_sum,
    Row0111Part05.hi_sum,
    Row0111Part06.hi_sum,
    Row0111Part07.hi_sum,
    Row0111Part08.hi_sum,
    Row0111Part09.hi_sum,
    Row0111Part10.hi_sum,
    Row0111Part11.hi_sum,
    Row0111Part12.hi_sum,
    Row0111Part13.hi_sum,
    Row0111Part14.hi_sum,
    Row0111Part15.hi_sum,
    Row0111Part16.hi_sum,
    Row0111Part17.hi_sum,
    Row0111Part18.hi_sum,
    Row0111Part19.hi_sum,
    Row0111Part20.hi_sum,
    Row0111Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (110 : Fin 1000) = true := by
  have hlo : (rowAt (110 : Fin 1000).val).lo = 0xb81d72c302303caaae8975beb78cdb02fea1a73b466a02c4e9d94789bf9ca4a5573dd85aee637e5f242640788fe65f89e11a95cc47cfa1c99518bff9c506695c202b8c3b8a47b87d86c0f61c76daef30ffaf288dcb5042797dffb35d4283c405d59b3fe5286ba2a8e583ca2fb6412253fcb7bc4e1bf3c58e05da2b1138a821a064b04357aa010acd0ca9bca969a7c50dbb9668eca8328aa819f1d79d1524f92b26dbf55787b4d19173a6966be858530ea37a9637bebc21c4148936de0cb3b75a1e65bb8c31612317c49c49eab59bc77374bf8e99f881289242c895e263414aca44e51d4de8c88662fcbc5e61f97cb46d443b331b2d0631dc3538849591f315b655ae240a0c7921cfa3f19850b55c13ea9b229a9b71b0f42101dfed1705a6d5591a223809085ce5c4ad3d95544120a83b9193507f4dac6ed69337cccf9d0604e4e4cc38eb55ea75bfcad7fc69f71649923742861bf5c27da52e3b9d83ffc344d63c87e675eb0845ac6221ca5498ef02b7e3efec964c24d63ef84fee69cb19ac58c7b48229dc1607b845798ab74495ed64c0baf62c632b57686692a6b29f3f84486d160211ebf3ee20e5556693071c43ae9d := by decide +kernel
  have hden : bracketDen (focusAt (110 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb81d72c302303caaae8975beb78cdb02fea1a73b466a02c4e9d94789bf9ca4a5573dd85aee637e5f242640788fe65f89e11a95cc47cfa1c99518bff9c506695c202b8c3b8a47b87d86c0f61c76daef30ffaf288dcb5042797dffb35d4283c405d59b3fe5286ba2a8e583ca2fb6412253fcb7bc4e1bf3c58e05da2b1138a821a064b04357aa010acd0ca9bca969a7c50dbb9668eca8328aa819f1d79d1524f92b26dbf55787b4d19173a6966be858530ea37a9637bebc21c4148936de0cb3b75a1e65bb8c31612317c49c49eab59bc77374bf8e99f881289242c895e263414aca44e51d4de8c88662fcbc5e61f97cb46d443b331b2d0631dc3538849591f315b655ae240a0c7921cfa3f19850b55c13ea9b229a9b71b0f42101dfed1705a6d5591a223809085ce5c4ad3d95544120a83b9193507f4dac6ed69337cccf9d0604e4e4cc38eb55ea75bfcad7fc69f71649923742861bf5c27da52e3b9d83ffc344d63c87e675eb0845ac6221ca5498ef02b7e3efec964c24d63ef84fee69cb19ac58c7b48229dc1607b845798ab74495ed64c0baf62c632b57686692a6b29f3f84486d160211ebf3ee20e5556693071c43ae9d : ℤ) + 5 = 0xb81d72c302303caaae8975beb78cdb02fea1a73b466a02c4e9d94789bf9ca4a5573dd85aee637e5f242640788fe65f89e11a95cc47cfa1c99518bff9c506695c202b8c3b8a47b87d86c0f61c76daef30ffaf288dcb5042797dffb35d4283c405d59b3fe5286ba2a8e583ca2fb6412253fcb7bc4e1bf3c58e05da2b1138a821a064b04357aa010acd0ca9bca969a7c50dbb9668eca8328aa819f1d79d1524f92b26dbf55787b4d19173a6966be858530ea37a9637bebc21c4148936de0cb3b75a1e65bb8c31612317c49c49eab59bc77374bf8e99f881289242c895e263414aca44e51d4de8c88662fcbc5e61f97cb46d443b331b2d0631dc3538849591f315b655ae240a0c7921cfa3f19850b55c13ea9b229a9b71b0f42101dfed1705a6d5591a223809085ce5c4ad3d95544120a83b9193507f4dac6ed69337cccf9d0604e4e4cc38eb55ea75bfcad7fc69f71649923742861bf5c27da52e3b9d83ffc344d63c87e675eb0845ac6221ca5498ef02b7e3efec964c24d63ef84fee69cb19ac58c7b48229dc1607b845798ab74495ed64c0baf62c632b57686692a6b29f3f84486d160211ebf3ee20e5556693071c43aea2 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0111 :
    betaHardy (catalogLo (110 : Fin 1000)) * betaHardy (catalogHi (110 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
