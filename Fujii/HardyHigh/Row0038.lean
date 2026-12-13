import Fujii.HardyHigh.Row0038Part00
import Fujii.HardyHigh.Row0038Part01
import Fujii.HardyHigh.Row0038Part02
import Fujii.HardyHigh.Row0038Part03
import Fujii.HardyHigh.Row0038Part04
import Fujii.HardyHigh.Row0038Part05
import Fujii.HardyHigh.Row0038Part06
import Fujii.HardyHigh.Row0038Part07
import Fujii.HardyHigh.Row0038Part08
import Fujii.HardyHigh.Row0038Part09
import Fujii.HardyHigh.Row0038Part10
import Fujii.HardyHigh.Row0038Part11
import Fujii.HardyHigh.Row0038Part12
import Fujii.HardyHigh.Row0038Part13
import Fujii.HardyHigh.Row0038Part14
import Fujii.HardyHigh.Row0038Part15
import Fujii.HardyHigh.Row0038Part16
import Fujii.HardyHigh.Row0038Part17
import Fujii.HardyHigh.Row0038Part18
import Fujii.HardyHigh.Row0038Part19
import Fujii.HardyHigh.Row0038Part20
import Fujii.HardyHigh.Row0038Part21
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
  ⟨highNodesPart00, Row0038Part00.lo⟩,
  ⟨highNodesPart01, Row0038Part01.lo⟩,
  ⟨highNodesPart02, Row0038Part02.lo⟩,
  ⟨highNodesPart03, Row0038Part03.lo⟩,
  ⟨highNodesPart04, Row0038Part04.lo⟩,
  ⟨highNodesPart05, Row0038Part05.lo⟩,
  ⟨highNodesPart06, Row0038Part06.lo⟩,
  ⟨highNodesPart07, Row0038Part07.lo⟩,
  ⟨highNodesPart08, Row0038Part08.lo⟩,
  ⟨highNodesPart09, Row0038Part09.lo⟩,
  ⟨highNodesPart10, Row0038Part10.lo⟩,
  ⟨highNodesPart11, Row0038Part11.lo⟩,
  ⟨highNodesPart12, Row0038Part12.lo⟩,
  ⟨highNodesPart13, Row0038Part13.lo⟩,
  ⟨highNodesPart14, Row0038Part14.lo⟩,
  ⟨highNodesPart15, Row0038Part15.lo⟩,
  ⟨highNodesPart16, Row0038Part16.lo⟩,
  ⟨highNodesPart17, Row0038Part17.lo⟩,
  ⟨highNodesPart18, Row0038Part18.lo⟩,
  ⟨highNodesPart19, Row0038Part19.lo⟩,
  ⟨highNodesPart20, Row0038Part20.lo⟩,
  ⟨highNodesPart21, Row0038Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x5035cb292ca716fe40b178ec48688cd5bc351035a66b53d6566dfec8cb128408c17893cdbec46a52d9c32cf81500425e7d63e8e6c7490ebd37035222a5650402a4d1d6ec16a8039d62a2c9ecaaa174d06d89a4b7c05603a8241bed4e197dd9d630197572c0ced84f57991a97f9c17e85c11e1ed95a0f077a1626ea5db462bab6cee81a583ef5b82b7646efdba073a384ef1b5ec281ef6a45d19802bbb59540e093654a9fbbd7a10d94b07cf18f251cea457853177609edacef2526a1aa80850376f058a4792bb4ce1012ab0871abfd3ca050fc913c1fbd9d05b7ff5f3604064bbdc56e017d176e6281d627c99084bd3fc3d6f8734103f8c7a5ddee6670f76654605efdb29112c17197a6ce45a02e3b29e3138931d4e582478b96a4717532db3d4b7357d0fbcb5724efdfd38a075469ae6238f8b2e98af973b21d02e7971028d38ce4852ce4f55ee5ae0e5042f450167d8b304c46d3274296dc4a61ca886fa8c458c3c0ae64ee2e8aa592a45cdb51ebcb0f705b7847d8fe9d275d9ff6da8c185206c1808513b793eea633edf157abeda5e9e4dfb79dd450768820effd5f43475a8de34169cfdd8bdaa0157fc9772d99091b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0038Part00.lo_sum,
    Row0038Part01.lo_sum,
    Row0038Part02.lo_sum,
    Row0038Part03.lo_sum,
    Row0038Part04.lo_sum,
    Row0038Part05.lo_sum,
    Row0038Part06.lo_sum,
    Row0038Part07.lo_sum,
    Row0038Part08.lo_sum,
    Row0038Part09.lo_sum,
    Row0038Part10.lo_sum,
    Row0038Part11.lo_sum,
    Row0038Part12.lo_sum,
    Row0038Part13.lo_sum,
    Row0038Part14.lo_sum,
    Row0038Part15.lo_sum,
    Row0038Part16.lo_sum,
    Row0038Part17.lo_sum,
    Row0038Part18.lo_sum,
    Row0038Part19.lo_sum,
    Row0038Part20.lo_sum,
    Row0038Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0038Part00.hi⟩,
  ⟨highNodesPart01, Row0038Part01.hi⟩,
  ⟨highNodesPart02, Row0038Part02.hi⟩,
  ⟨highNodesPart03, Row0038Part03.hi⟩,
  ⟨highNodesPart04, Row0038Part04.hi⟩,
  ⟨highNodesPart05, Row0038Part05.hi⟩,
  ⟨highNodesPart06, Row0038Part06.hi⟩,
  ⟨highNodesPart07, Row0038Part07.hi⟩,
  ⟨highNodesPart08, Row0038Part08.hi⟩,
  ⟨highNodesPart09, Row0038Part09.hi⟩,
  ⟨highNodesPart10, Row0038Part10.hi⟩,
  ⟨highNodesPart11, Row0038Part11.hi⟩,
  ⟨highNodesPart12, Row0038Part12.hi⟩,
  ⟨highNodesPart13, Row0038Part13.hi⟩,
  ⟨highNodesPart14, Row0038Part14.hi⟩,
  ⟨highNodesPart15, Row0038Part15.hi⟩,
  ⟨highNodesPart16, Row0038Part16.hi⟩,
  ⟨highNodesPart17, Row0038Part17.hi⟩,
  ⟨highNodesPart18, Row0038Part18.hi⟩,
  ⟨highNodesPart19, Row0038Part19.hi⟩,
  ⟨highNodesPart20, Row0038Part20.hi⟩,
  ⟨highNodesPart21, Row0038Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x5035cb292ca716fe40b178ec48688cd5bc351035a66b53d6566dfec8cb128408c17893cdbec46a52d9c32cf81500425e7d63e8e6c7490ebd37035222a5650402a4d1d6ec16a8039d62a2c9ecaaa174d06d89a4b7c05603a8241bed4e197dd9d630197572c0ced84f57991a97f9c17e85c11e1ed95a0f077a1626ea5db462bab6cee81a583ef5b82b7646efdba073a384ef1b5ec281ef6a45d19802bbb59540e093654a9fbbd7a10d94b07cf18f251cea457853177609edacef2526a1aa80850376f058a4792bb4ce1012ab0871abfd3ca050fc913c1fbd9d05b7ff5f3604064bbdc56e017d176e6281d627c99084bd3fc3d6f8734103f8c7a5ddee6670f76654605efdb29112c17197a6ce45a02e3b29e3138931d4e582478b96a4717532db3d4b7357d0fbcb5724efdfd38a075469ae6238f8b2e98af973b21d02e7971028d38ce4852ce4f55ee5ae0e5042f450167d8b304c46d3274296dc4a61ca886fa8c458c3c0ae64ee2e8aa592a45cdb51ebcb0f705b7847d8fe9d275d9ff6da8c185206c1808513b793eea633edf157abeda5e9e4dfb79dd450768820effd5f43475a8de34169cfdd8bdaa0157fc9772d990920 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0038Part00.hi_sum,
    Row0038Part01.hi_sum,
    Row0038Part02.hi_sum,
    Row0038Part03.hi_sum,
    Row0038Part04.hi_sum,
    Row0038Part05.hi_sum,
    Row0038Part06.hi_sum,
    Row0038Part07.hi_sum,
    Row0038Part08.hi_sum,
    Row0038Part09.hi_sum,
    Row0038Part10.hi_sum,
    Row0038Part11.hi_sum,
    Row0038Part12.hi_sum,
    Row0038Part13.hi_sum,
    Row0038Part14.hi_sum,
    Row0038Part15.hi_sum,
    Row0038Part16.hi_sum,
    Row0038Part17.hi_sum,
    Row0038Part18.hi_sum,
    Row0038Part19.hi_sum,
    Row0038Part20.hi_sum,
    Row0038Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (37 : Fin 1000) = true := by
  have hlo : (rowAt (37 : Fin 1000).val).lo = 0x5035cb292ca716fe40b178ec48688cd5bc351035a66b53d6566dfec8cb128408c17893cdbec46a52d9c32cf81500425e7d63e8e6c7490ebd37035222a5650402a4d1d6ec16a8039d62a2c9ecaaa174d06d89a4b7c05603a8241bed4e197dd9d630197572c0ced84f57991a97f9c17e85c11e1ed95a0f077a1626ea5db462bab6cee81a583ef5b82b7646efdba073a384ef1b5ec281ef6a45d19802bbb59540e093654a9fbbd7a10d94b07cf18f251cea457853177609edacef2526a1aa80850376f058a4792bb4ce1012ab0871abfd3ca050fc913c1fbd9d05b7ff5f3604064bbdc56e017d176e6281d627c99084bd3fc3d6f8734103f8c7a5ddee6670f76654605efdb29112c17197a6ce45a02e3b29e3138931d4e582478b96a4717532db3d4b7357d0fbcb5724efdfd38a075469ae6238f8b2e98af973b21d02e7971028d38ce4852ce4f55ee5ae0e5042f450167d8b304c46d3274296dc4a61ca886fa8c458c3c0ae64ee2e8aa592a45cdb51ebcb0f705b7847d8fe9d275d9ff6da8c185206c1808513b793eea633edf157abeda5e9e4dfb79dd450768820effd5f43475a8de34169cfdd8bdaa0157fc9772d99091b := by decide +kernel
  have hden : bracketDen (focusAt (37 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x5035cb292ca716fe40b178ec48688cd5bc351035a66b53d6566dfec8cb128408c17893cdbec46a52d9c32cf81500425e7d63e8e6c7490ebd37035222a5650402a4d1d6ec16a8039d62a2c9ecaaa174d06d89a4b7c05603a8241bed4e197dd9d630197572c0ced84f57991a97f9c17e85c11e1ed95a0f077a1626ea5db462bab6cee81a583ef5b82b7646efdba073a384ef1b5ec281ef6a45d19802bbb59540e093654a9fbbd7a10d94b07cf18f251cea457853177609edacef2526a1aa80850376f058a4792bb4ce1012ab0871abfd3ca050fc913c1fbd9d05b7ff5f3604064bbdc56e017d176e6281d627c99084bd3fc3d6f8734103f8c7a5ddee6670f76654605efdb29112c17197a6ce45a02e3b29e3138931d4e582478b96a4717532db3d4b7357d0fbcb5724efdfd38a075469ae6238f8b2e98af973b21d02e7971028d38ce4852ce4f55ee5ae0e5042f450167d8b304c46d3274296dc4a61ca886fa8c458c3c0ae64ee2e8aa592a45cdb51ebcb0f705b7847d8fe9d275d9ff6da8c185206c1808513b793eea633edf157abeda5e9e4dfb79dd450768820effd5f43475a8de34169cfdd8bdaa0157fc9772d99091b : ℤ) + 5 = 0x5035cb292ca716fe40b178ec48688cd5bc351035a66b53d6566dfec8cb128408c17893cdbec46a52d9c32cf81500425e7d63e8e6c7490ebd37035222a5650402a4d1d6ec16a8039d62a2c9ecaaa174d06d89a4b7c05603a8241bed4e197dd9d630197572c0ced84f57991a97f9c17e85c11e1ed95a0f077a1626ea5db462bab6cee81a583ef5b82b7646efdba073a384ef1b5ec281ef6a45d19802bbb59540e093654a9fbbd7a10d94b07cf18f251cea457853177609edacef2526a1aa80850376f058a4792bb4ce1012ab0871abfd3ca050fc913c1fbd9d05b7ff5f3604064bbdc56e017d176e6281d627c99084bd3fc3d6f8734103f8c7a5ddee6670f76654605efdb29112c17197a6ce45a02e3b29e3138931d4e582478b96a4717532db3d4b7357d0fbcb5724efdfd38a075469ae6238f8b2e98af973b21d02e7971028d38ce4852ce4f55ee5ae0e5042f450167d8b304c46d3274296dc4a61ca886fa8c458c3c0ae64ee2e8aa592a45cdb51ebcb0f705b7847d8fe9d275d9ff6da8c185206c1808513b793eea633edf157abeda5e9e4dfb79dd450768820effd5f43475a8de34169cfdd8bdaa0157fc9772d990920 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0038 :
    betaHardy (catalogLo (37 : Fin 1000)) * betaHardy (catalogHi (37 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
