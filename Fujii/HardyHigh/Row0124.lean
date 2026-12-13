import Fujii.HardyHigh.Row0124Part00
import Fujii.HardyHigh.Row0124Part01
import Fujii.HardyHigh.Row0124Part02
import Fujii.HardyHigh.Row0124Part03
import Fujii.HardyHigh.Row0124Part04
import Fujii.HardyHigh.Row0124Part05
import Fujii.HardyHigh.Row0124Part06
import Fujii.HardyHigh.Row0124Part07
import Fujii.HardyHigh.Row0124Part08
import Fujii.HardyHigh.Row0124Part09
import Fujii.HardyHigh.Row0124Part10
import Fujii.HardyHigh.Row0124Part11
import Fujii.HardyHigh.Row0124Part12
import Fujii.HardyHigh.Row0124Part13
import Fujii.HardyHigh.Row0124Part14
import Fujii.HardyHigh.Row0124Part15
import Fujii.HardyHigh.Row0124Part16
import Fujii.HardyHigh.Row0124Part17
import Fujii.HardyHigh.Row0124Part18
import Fujii.HardyHigh.Row0124Part19
import Fujii.HardyHigh.Row0124Part20
import Fujii.HardyHigh.Row0124Part21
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
  ⟨highNodesPart00, Row0124Part00.lo⟩,
  ⟨highNodesPart01, Row0124Part01.lo⟩,
  ⟨highNodesPart02, Row0124Part02.lo⟩,
  ⟨highNodesPart03, Row0124Part03.lo⟩,
  ⟨highNodesPart04, Row0124Part04.lo⟩,
  ⟨highNodesPart05, Row0124Part05.lo⟩,
  ⟨highNodesPart06, Row0124Part06.lo⟩,
  ⟨highNodesPart07, Row0124Part07.lo⟩,
  ⟨highNodesPart08, Row0124Part08.lo⟩,
  ⟨highNodesPart09, Row0124Part09.lo⟩,
  ⟨highNodesPart10, Row0124Part10.lo⟩,
  ⟨highNodesPart11, Row0124Part11.lo⟩,
  ⟨highNodesPart12, Row0124Part12.lo⟩,
  ⟨highNodesPart13, Row0124Part13.lo⟩,
  ⟨highNodesPart14, Row0124Part14.lo⟩,
  ⟨highNodesPart15, Row0124Part15.lo⟩,
  ⟨highNodesPart16, Row0124Part16.lo⟩,
  ⟨highNodesPart17, Row0124Part17.lo⟩,
  ⟨highNodesPart18, Row0124Part18.lo⟩,
  ⟨highNodesPart19, Row0124Part19.lo⟩,
  ⟨highNodesPart20, Row0124Part20.lo⟩,
  ⟨highNodesPart21, Row0124Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc8e6d06dc4710594ba0b32634f298d4eef8d96a53db99582180e3f7d74b11fba19dc5e86c81f786e24d56ad668ec2677f771c75ea1bec4978679bc4f8b7b34b3409f8d96a0d73f6560197adef307ee1e8399bb2cc3f8d4d1dc3c30c7fb97c262671a63114f046cbee989ccea970d3754503fed5a6303159ad15bf4e7656053d5476cbcebca2f1a9787c197efceb8d52e5b138ee957916abf4deee3ce42b90d4a2e24e123d4b5d4932d2a933db86684cf92a34545d46188a3e58887d8e1f97af5f9f2419b47d3a33211046a3bcaca617885aa4f18908c0f2c326c94a86c22a1f27497bdc7a40354e447c35694d38c811651e505801dc8bb23fc1898d03ec35f6334c79e55e2b4d309a207917891712f0c4ebd81749c54d7d9c1cf21a4cf2e3cf85ef7ae23a1578ada5c21655eac905e48baf2ac065799b3c2175fc7121ce85ca97c0e67aafbcb90654e6668b077a3bd22f6180a28615e463bd4ba52b05d783376e31c318e2558ac01dc996a011dda8fcb65de728d604ac31ff6c77d2cb1e411c44defe2fceb5a0330e86469f50971de8ddf8dcc441dbe9ed0712a69f8a647b8b1c5b9aa5e5414b712d48290f5b403e1bbf7 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0124Part00.lo_sum,
    Row0124Part01.lo_sum,
    Row0124Part02.lo_sum,
    Row0124Part03.lo_sum,
    Row0124Part04.lo_sum,
    Row0124Part05.lo_sum,
    Row0124Part06.lo_sum,
    Row0124Part07.lo_sum,
    Row0124Part08.lo_sum,
    Row0124Part09.lo_sum,
    Row0124Part10.lo_sum,
    Row0124Part11.lo_sum,
    Row0124Part12.lo_sum,
    Row0124Part13.lo_sum,
    Row0124Part14.lo_sum,
    Row0124Part15.lo_sum,
    Row0124Part16.lo_sum,
    Row0124Part17.lo_sum,
    Row0124Part18.lo_sum,
    Row0124Part19.lo_sum,
    Row0124Part20.lo_sum,
    Row0124Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0124Part00.hi⟩,
  ⟨highNodesPart01, Row0124Part01.hi⟩,
  ⟨highNodesPart02, Row0124Part02.hi⟩,
  ⟨highNodesPart03, Row0124Part03.hi⟩,
  ⟨highNodesPart04, Row0124Part04.hi⟩,
  ⟨highNodesPart05, Row0124Part05.hi⟩,
  ⟨highNodesPart06, Row0124Part06.hi⟩,
  ⟨highNodesPart07, Row0124Part07.hi⟩,
  ⟨highNodesPart08, Row0124Part08.hi⟩,
  ⟨highNodesPart09, Row0124Part09.hi⟩,
  ⟨highNodesPart10, Row0124Part10.hi⟩,
  ⟨highNodesPart11, Row0124Part11.hi⟩,
  ⟨highNodesPart12, Row0124Part12.hi⟩,
  ⟨highNodesPart13, Row0124Part13.hi⟩,
  ⟨highNodesPart14, Row0124Part14.hi⟩,
  ⟨highNodesPart15, Row0124Part15.hi⟩,
  ⟨highNodesPart16, Row0124Part16.hi⟩,
  ⟨highNodesPart17, Row0124Part17.hi⟩,
  ⟨highNodesPart18, Row0124Part18.hi⟩,
  ⟨highNodesPart19, Row0124Part19.hi⟩,
  ⟨highNodesPart20, Row0124Part20.hi⟩,
  ⟨highNodesPart21, Row0124Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc8e6d06dc4710594ba0b32634f298d4eef8d96a53db99582180e3f7d74b11fba19dc5e86c81f786e24d56ad668ec2677f771c75ea1bec4978679bc4f8b7b34b3409f8d96a0d73f6560197adef307ee1e8399bb2cc3f8d4d1dc3c30c7fb97c262671a63114f046cbee989ccea970d3754503fed5a6303159ad15bf4e7656053d5476cbcebca2f1a9787c197efceb8d52e5b138ee957916abf4deee3ce42b90d4a2e24e123d4b5d4932d2a933db86684cf92a34545d46188a3e58887d8e1f97af5f9f2419b47d3a33211046a3bcaca617885aa4f18908c0f2c326c94a86c22a1f27497bdc7a40354e447c35694d38c811651e505801dc8bb23fc1898d03ec35f6334c79e55e2b4d309a207917891712f0c4ebd81749c54d7d9c1cf21a4cf2e3cf85ef7ae23a1578ada5c21655eac905e48baf2ac065799b3c2175fc7121ce85ca97c0e67aafbcb90654e6668b077a3bd22f6180a28615e463bd4ba52b05d783376e31c318e2558ac01dc996a011dda8fcb65de728d604ac31ff6c77d2cb1e411c44defe2fceb5a0330e86469f50971de8ddf8dcc441dbe9ed0712a69f8a647b8b1c5b9aa5e5414b712d48290f5b403e1bbfc (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0124Part00.hi_sum,
    Row0124Part01.hi_sum,
    Row0124Part02.hi_sum,
    Row0124Part03.hi_sum,
    Row0124Part04.hi_sum,
    Row0124Part05.hi_sum,
    Row0124Part06.hi_sum,
    Row0124Part07.hi_sum,
    Row0124Part08.hi_sum,
    Row0124Part09.hi_sum,
    Row0124Part10.hi_sum,
    Row0124Part11.hi_sum,
    Row0124Part12.hi_sum,
    Row0124Part13.hi_sum,
    Row0124Part14.hi_sum,
    Row0124Part15.hi_sum,
    Row0124Part16.hi_sum,
    Row0124Part17.hi_sum,
    Row0124Part18.hi_sum,
    Row0124Part19.hi_sum,
    Row0124Part20.hi_sum,
    Row0124Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (123 : Fin 1000) = true := by
  have hlo : (rowAt (123 : Fin 1000).val).lo = 0xc8e6d06dc4710594ba0b32634f298d4eef8d96a53db99582180e3f7d74b11fba19dc5e86c81f786e24d56ad668ec2677f771c75ea1bec4978679bc4f8b7b34b3409f8d96a0d73f6560197adef307ee1e8399bb2cc3f8d4d1dc3c30c7fb97c262671a63114f046cbee989ccea970d3754503fed5a6303159ad15bf4e7656053d5476cbcebca2f1a9787c197efceb8d52e5b138ee957916abf4deee3ce42b90d4a2e24e123d4b5d4932d2a933db86684cf92a34545d46188a3e58887d8e1f97af5f9f2419b47d3a33211046a3bcaca617885aa4f18908c0f2c326c94a86c22a1f27497bdc7a40354e447c35694d38c811651e505801dc8bb23fc1898d03ec35f6334c79e55e2b4d309a207917891712f0c4ebd81749c54d7d9c1cf21a4cf2e3cf85ef7ae23a1578ada5c21655eac905e48baf2ac065799b3c2175fc7121ce85ca97c0e67aafbcb90654e6668b077a3bd22f6180a28615e463bd4ba52b05d783376e31c318e2558ac01dc996a011dda8fcb65de728d604ac31ff6c77d2cb1e411c44defe2fceb5a0330e86469f50971de8ddf8dcc441dbe9ed0712a69f8a647b8b1c5b9aa5e5414b712d48290f5b403e1bbf7 := by decide +kernel
  have hden : bracketDen (focusAt (123 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc8e6d06dc4710594ba0b32634f298d4eef8d96a53db99582180e3f7d74b11fba19dc5e86c81f786e24d56ad668ec2677f771c75ea1bec4978679bc4f8b7b34b3409f8d96a0d73f6560197adef307ee1e8399bb2cc3f8d4d1dc3c30c7fb97c262671a63114f046cbee989ccea970d3754503fed5a6303159ad15bf4e7656053d5476cbcebca2f1a9787c197efceb8d52e5b138ee957916abf4deee3ce42b90d4a2e24e123d4b5d4932d2a933db86684cf92a34545d46188a3e58887d8e1f97af5f9f2419b47d3a33211046a3bcaca617885aa4f18908c0f2c326c94a86c22a1f27497bdc7a40354e447c35694d38c811651e505801dc8bb23fc1898d03ec35f6334c79e55e2b4d309a207917891712f0c4ebd81749c54d7d9c1cf21a4cf2e3cf85ef7ae23a1578ada5c21655eac905e48baf2ac065799b3c2175fc7121ce85ca97c0e67aafbcb90654e6668b077a3bd22f6180a28615e463bd4ba52b05d783376e31c318e2558ac01dc996a011dda8fcb65de728d604ac31ff6c77d2cb1e411c44defe2fceb5a0330e86469f50971de8ddf8dcc441dbe9ed0712a69f8a647b8b1c5b9aa5e5414b712d48290f5b403e1bbf7 : ℤ) + 5 = 0xc8e6d06dc4710594ba0b32634f298d4eef8d96a53db99582180e3f7d74b11fba19dc5e86c81f786e24d56ad668ec2677f771c75ea1bec4978679bc4f8b7b34b3409f8d96a0d73f6560197adef307ee1e8399bb2cc3f8d4d1dc3c30c7fb97c262671a63114f046cbee989ccea970d3754503fed5a6303159ad15bf4e7656053d5476cbcebca2f1a9787c197efceb8d52e5b138ee957916abf4deee3ce42b90d4a2e24e123d4b5d4932d2a933db86684cf92a34545d46188a3e58887d8e1f97af5f9f2419b47d3a33211046a3bcaca617885aa4f18908c0f2c326c94a86c22a1f27497bdc7a40354e447c35694d38c811651e505801dc8bb23fc1898d03ec35f6334c79e55e2b4d309a207917891712f0c4ebd81749c54d7d9c1cf21a4cf2e3cf85ef7ae23a1578ada5c21655eac905e48baf2ac065799b3c2175fc7121ce85ca97c0e67aafbcb90654e6668b077a3bd22f6180a28615e463bd4ba52b05d783376e31c318e2558ac01dc996a011dda8fcb65de728d604ac31ff6c77d2cb1e411c44defe2fceb5a0330e86469f50971de8ddf8dcc441dbe9ed0712a69f8a647b8b1c5b9aa5e5414b712d48290f5b403e1bbfc by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0124 :
    betaHardy (catalogLo (123 : Fin 1000)) * betaHardy (catalogHi (123 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
