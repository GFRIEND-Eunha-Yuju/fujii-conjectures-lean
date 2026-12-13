import Fujii.HardyHigh.Row0152Part00
import Fujii.HardyHigh.Row0152Part01
import Fujii.HardyHigh.Row0152Part02
import Fujii.HardyHigh.Row0152Part03
import Fujii.HardyHigh.Row0152Part04
import Fujii.HardyHigh.Row0152Part05
import Fujii.HardyHigh.Row0152Part06
import Fujii.HardyHigh.Row0152Part07
import Fujii.HardyHigh.Row0152Part08
import Fujii.HardyHigh.Row0152Part09
import Fujii.HardyHigh.Row0152Part10
import Fujii.HardyHigh.Row0152Part11
import Fujii.HardyHigh.Row0152Part12
import Fujii.HardyHigh.Row0152Part13
import Fujii.HardyHigh.Row0152Part14
import Fujii.HardyHigh.Row0152Part15
import Fujii.HardyHigh.Row0152Part16
import Fujii.HardyHigh.Row0152Part17
import Fujii.HardyHigh.Row0152Part18
import Fujii.HardyHigh.Row0152Part19
import Fujii.HardyHigh.Row0152Part20
import Fujii.HardyHigh.Row0152Part21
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
  ⟨highNodesPart00, Row0152Part00.lo⟩,
  ⟨highNodesPart01, Row0152Part01.lo⟩,
  ⟨highNodesPart02, Row0152Part02.lo⟩,
  ⟨highNodesPart03, Row0152Part03.lo⟩,
  ⟨highNodesPart04, Row0152Part04.lo⟩,
  ⟨highNodesPart05, Row0152Part05.lo⟩,
  ⟨highNodesPart06, Row0152Part06.lo⟩,
  ⟨highNodesPart07, Row0152Part07.lo⟩,
  ⟨highNodesPart08, Row0152Part08.lo⟩,
  ⟨highNodesPart09, Row0152Part09.lo⟩,
  ⟨highNodesPart10, Row0152Part10.lo⟩,
  ⟨highNodesPart11, Row0152Part11.lo⟩,
  ⟨highNodesPart12, Row0152Part12.lo⟩,
  ⟨highNodesPart13, Row0152Part13.lo⟩,
  ⟨highNodesPart14, Row0152Part14.lo⟩,
  ⟨highNodesPart15, Row0152Part15.lo⟩,
  ⟨highNodesPart16, Row0152Part16.lo⟩,
  ⟨highNodesPart17, Row0152Part17.lo⟩,
  ⟨highNodesPart18, Row0152Part18.lo⟩,
  ⟨highNodesPart19, Row0152Part19.lo⟩,
  ⟨highNodesPart20, Row0152Part20.lo⟩,
  ⟨highNodesPart21, Row0152Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xec3dd6e897c748a0465bbd148e1348fcd5d9713b6adb84318612a9e46dfee8eab273d06b0d86b504617c437d69061f3ec196b07c78a11a3d48def6c5c4219cfcaf5a576ec77960e4a5b82a91920053f40fd0e955464f51e180238186e718b34ded9617367530b2f2a05411a733aac6968a406d299a320db76e8c84017ace874387379f5afce7ed9cdee74ad011c3562017cc3afd456026c7482ea7ab40da3d7226c3b18864e2a2c8672a299086264d76a92efe7da8855eb75bc4b6cf39c2dffad0ec31beec41f6213a4bd0ded9f46bed260b4c02968113d64d6aae79cad00515b77b05702554fad13cbdf72424867eda020ca6becd8617de2f4218e6b57e39d96c24a3cf2cd3cfe277d5cc8091c677e8bb42aafcb0f22bc28d2405f8f62a1e81ceab60c910e9553c7cc83120d0371161b949793326f3f63ef2602097d26d57442ebb60ef0f144f371457a8f1242be6116de36d0d0d549ee73e5202bb0d294037990855d86e8d9cb5968a8af407360f568c9671bcb12b1ba0a3dde8f347bcc7421a61de853fb1c3d71aa71564c1932cf741e4ffe0d9360345e24a5bd6157fbffe57d7df35205a9688fd9851f6ab50ca9926 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0152Part00.lo_sum,
    Row0152Part01.lo_sum,
    Row0152Part02.lo_sum,
    Row0152Part03.lo_sum,
    Row0152Part04.lo_sum,
    Row0152Part05.lo_sum,
    Row0152Part06.lo_sum,
    Row0152Part07.lo_sum,
    Row0152Part08.lo_sum,
    Row0152Part09.lo_sum,
    Row0152Part10.lo_sum,
    Row0152Part11.lo_sum,
    Row0152Part12.lo_sum,
    Row0152Part13.lo_sum,
    Row0152Part14.lo_sum,
    Row0152Part15.lo_sum,
    Row0152Part16.lo_sum,
    Row0152Part17.lo_sum,
    Row0152Part18.lo_sum,
    Row0152Part19.lo_sum,
    Row0152Part20.lo_sum,
    Row0152Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0152Part00.hi⟩,
  ⟨highNodesPart01, Row0152Part01.hi⟩,
  ⟨highNodesPart02, Row0152Part02.hi⟩,
  ⟨highNodesPart03, Row0152Part03.hi⟩,
  ⟨highNodesPart04, Row0152Part04.hi⟩,
  ⟨highNodesPart05, Row0152Part05.hi⟩,
  ⟨highNodesPart06, Row0152Part06.hi⟩,
  ⟨highNodesPart07, Row0152Part07.hi⟩,
  ⟨highNodesPart08, Row0152Part08.hi⟩,
  ⟨highNodesPart09, Row0152Part09.hi⟩,
  ⟨highNodesPart10, Row0152Part10.hi⟩,
  ⟨highNodesPart11, Row0152Part11.hi⟩,
  ⟨highNodesPart12, Row0152Part12.hi⟩,
  ⟨highNodesPart13, Row0152Part13.hi⟩,
  ⟨highNodesPart14, Row0152Part14.hi⟩,
  ⟨highNodesPart15, Row0152Part15.hi⟩,
  ⟨highNodesPart16, Row0152Part16.hi⟩,
  ⟨highNodesPart17, Row0152Part17.hi⟩,
  ⟨highNodesPart18, Row0152Part18.hi⟩,
  ⟨highNodesPart19, Row0152Part19.hi⟩,
  ⟨highNodesPart20, Row0152Part20.hi⟩,
  ⟨highNodesPart21, Row0152Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xec3dd6e897c748a0465bbd148e1348fcd5d9713b6adb84318612a9e46dfee8eab273d06b0d86b504617c437d69061f3ec196b07c78a11a3d48def6c5c4219cfcaf5a576ec77960e4a5b82a91920053f40fd0e955464f51e180238186e718b34ded9617367530b2f2a05411a733aac6968a406d299a320db76e8c84017ace874387379f5afce7ed9cdee74ad011c3562017cc3afd456026c7482ea7ab40da3d7226c3b18864e2a2c8672a299086264d76a92efe7da8855eb75bc4b6cf39c2dffad0ec31beec41f6213a4bd0ded9f46bed260b4c02968113d64d6aae79cad00515b77b05702554fad13cbdf72424867eda020ca6becd8617de2f4218e6b57e39d96c24a3cf2cd3cfe277d5cc8091c677e8bb42aafcb0f22bc28d2405f8f62a1e81ceab60c910e9553c7cc83120d0371161b949793326f3f63ef2602097d26d57442ebb60ef0f144f371457a8f1242be6116de36d0d0d549ee73e5202bb0d294037990855d86e8d9cb5968a8af407360f568c9671bcb12b1ba0a3dde8f347bcc7421a61de853fb1c3d71aa71564c1932cf741e4ffe0d9360345e24a5bd6157fbffe57d7df35205a9688fd9851f6ab50ca992b (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0152Part00.hi_sum,
    Row0152Part01.hi_sum,
    Row0152Part02.hi_sum,
    Row0152Part03.hi_sum,
    Row0152Part04.hi_sum,
    Row0152Part05.hi_sum,
    Row0152Part06.hi_sum,
    Row0152Part07.hi_sum,
    Row0152Part08.hi_sum,
    Row0152Part09.hi_sum,
    Row0152Part10.hi_sum,
    Row0152Part11.hi_sum,
    Row0152Part12.hi_sum,
    Row0152Part13.hi_sum,
    Row0152Part14.hi_sum,
    Row0152Part15.hi_sum,
    Row0152Part16.hi_sum,
    Row0152Part17.hi_sum,
    Row0152Part18.hi_sum,
    Row0152Part19.hi_sum,
    Row0152Part20.hi_sum,
    Row0152Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (151 : Fin 1000) = true := by
  have hlo : (rowAt (151 : Fin 1000).val).lo = 0xec3dd6e897c748a0465bbd148e1348fcd5d9713b6adb84318612a9e46dfee8eab273d06b0d86b504617c437d69061f3ec196b07c78a11a3d48def6c5c4219cfcaf5a576ec77960e4a5b82a91920053f40fd0e955464f51e180238186e718b34ded9617367530b2f2a05411a733aac6968a406d299a320db76e8c84017ace874387379f5afce7ed9cdee74ad011c3562017cc3afd456026c7482ea7ab40da3d7226c3b18864e2a2c8672a299086264d76a92efe7da8855eb75bc4b6cf39c2dffad0ec31beec41f6213a4bd0ded9f46bed260b4c02968113d64d6aae79cad00515b77b05702554fad13cbdf72424867eda020ca6becd8617de2f4218e6b57e39d96c24a3cf2cd3cfe277d5cc8091c677e8bb42aafcb0f22bc28d2405f8f62a1e81ceab60c910e9553c7cc83120d0371161b949793326f3f63ef2602097d26d57442ebb60ef0f144f371457a8f1242be6116de36d0d0d549ee73e5202bb0d294037990855d86e8d9cb5968a8af407360f568c9671bcb12b1ba0a3dde8f347bcc7421a61de853fb1c3d71aa71564c1932cf741e4ffe0d9360345e24a5bd6157fbffe57d7df35205a9688fd9851f6ab50ca9926 := by decide +kernel
  have hden : bracketDen (focusAt (151 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xec3dd6e897c748a0465bbd148e1348fcd5d9713b6adb84318612a9e46dfee8eab273d06b0d86b504617c437d69061f3ec196b07c78a11a3d48def6c5c4219cfcaf5a576ec77960e4a5b82a91920053f40fd0e955464f51e180238186e718b34ded9617367530b2f2a05411a733aac6968a406d299a320db76e8c84017ace874387379f5afce7ed9cdee74ad011c3562017cc3afd456026c7482ea7ab40da3d7226c3b18864e2a2c8672a299086264d76a92efe7da8855eb75bc4b6cf39c2dffad0ec31beec41f6213a4bd0ded9f46bed260b4c02968113d64d6aae79cad00515b77b05702554fad13cbdf72424867eda020ca6becd8617de2f4218e6b57e39d96c24a3cf2cd3cfe277d5cc8091c677e8bb42aafcb0f22bc28d2405f8f62a1e81ceab60c910e9553c7cc83120d0371161b949793326f3f63ef2602097d26d57442ebb60ef0f144f371457a8f1242be6116de36d0d0d549ee73e5202bb0d294037990855d86e8d9cb5968a8af407360f568c9671bcb12b1ba0a3dde8f347bcc7421a61de853fb1c3d71aa71564c1932cf741e4ffe0d9360345e24a5bd6157fbffe57d7df35205a9688fd9851f6ab50ca9926 : ℤ) + 5 = 0xec3dd6e897c748a0465bbd148e1348fcd5d9713b6adb84318612a9e46dfee8eab273d06b0d86b504617c437d69061f3ec196b07c78a11a3d48def6c5c4219cfcaf5a576ec77960e4a5b82a91920053f40fd0e955464f51e180238186e718b34ded9617367530b2f2a05411a733aac6968a406d299a320db76e8c84017ace874387379f5afce7ed9cdee74ad011c3562017cc3afd456026c7482ea7ab40da3d7226c3b18864e2a2c8672a299086264d76a92efe7da8855eb75bc4b6cf39c2dffad0ec31beec41f6213a4bd0ded9f46bed260b4c02968113d64d6aae79cad00515b77b05702554fad13cbdf72424867eda020ca6becd8617de2f4218e6b57e39d96c24a3cf2cd3cfe277d5cc8091c677e8bb42aafcb0f22bc28d2405f8f62a1e81ceab60c910e9553c7cc83120d0371161b949793326f3f63ef2602097d26d57442ebb60ef0f144f371457a8f1242be6116de36d0d0d549ee73e5202bb0d294037990855d86e8d9cb5968a8af407360f568c9671bcb12b1ba0a3dde8f347bcc7421a61de853fb1c3d71aa71564c1932cf741e4ffe0d9360345e24a5bd6157fbffe57d7df35205a9688fd9851f6ab50ca992b by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0152 :
    betaHardy (catalogLo (151 : Fin 1000)) * betaHardy (catalogHi (151 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
