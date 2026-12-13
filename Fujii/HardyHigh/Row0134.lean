import Fujii.HardyHigh.Row0134Part00
import Fujii.HardyHigh.Row0134Part01
import Fujii.HardyHigh.Row0134Part02
import Fujii.HardyHigh.Row0134Part03
import Fujii.HardyHigh.Row0134Part04
import Fujii.HardyHigh.Row0134Part05
import Fujii.HardyHigh.Row0134Part06
import Fujii.HardyHigh.Row0134Part07
import Fujii.HardyHigh.Row0134Part08
import Fujii.HardyHigh.Row0134Part09
import Fujii.HardyHigh.Row0134Part10
import Fujii.HardyHigh.Row0134Part11
import Fujii.HardyHigh.Row0134Part12
import Fujii.HardyHigh.Row0134Part13
import Fujii.HardyHigh.Row0134Part14
import Fujii.HardyHigh.Row0134Part15
import Fujii.HardyHigh.Row0134Part16
import Fujii.HardyHigh.Row0134Part17
import Fujii.HardyHigh.Row0134Part18
import Fujii.HardyHigh.Row0134Part19
import Fujii.HardyHigh.Row0134Part20
import Fujii.HardyHigh.Row0134Part21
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
  ⟨highNodesPart00, Row0134Part00.lo⟩,
  ⟨highNodesPart01, Row0134Part01.lo⟩,
  ⟨highNodesPart02, Row0134Part02.lo⟩,
  ⟨highNodesPart03, Row0134Part03.lo⟩,
  ⟨highNodesPart04, Row0134Part04.lo⟩,
  ⟨highNodesPart05, Row0134Part05.lo⟩,
  ⟨highNodesPart06, Row0134Part06.lo⟩,
  ⟨highNodesPart07, Row0134Part07.lo⟩,
  ⟨highNodesPart08, Row0134Part08.lo⟩,
  ⟨highNodesPart09, Row0134Part09.lo⟩,
  ⟨highNodesPart10, Row0134Part10.lo⟩,
  ⟨highNodesPart11, Row0134Part11.lo⟩,
  ⟨highNodesPart12, Row0134Part12.lo⟩,
  ⟨highNodesPart13, Row0134Part13.lo⟩,
  ⟨highNodesPart14, Row0134Part14.lo⟩,
  ⟨highNodesPart15, Row0134Part15.lo⟩,
  ⟨highNodesPart16, Row0134Part16.lo⟩,
  ⟨highNodesPart17, Row0134Part17.lo⟩,
  ⟨highNodesPart18, Row0134Part18.lo⟩,
  ⟨highNodesPart19, Row0134Part19.lo⟩,
  ⟨highNodesPart20, Row0134Part20.lo⟩,
  ⟨highNodesPart21, Row0134Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd5c308157db49306a081e3dfcc387e6b56c69930d91f8709cc1eb48f86eff9ed414ef7500faa9525c15d3fa1fd8a22ab90d71d18b4c84ce83fde98e7b98d78745fafe097ffa3e10bb6dd11784233834a1daad7455b82c489fd10a6a1023709d0134eb93771d318830a22614541bbe12fd45e05161c7d0860841b331f0f4dc6c2b1ac00ba058ddf7699c0f79c4d0ac950d64cd8bf65d4dd787e568308650eaa0a741e8efb64181422f9f7326c51e9ccffa00d6f831bc7f998993f8e000d70c8507b2cb194153300729f8bb69c210ae2d0346f50600b36bd04e54c657b462f7f2b6c9a021fcd507d44140a23d588af64cbc10a5ef30afd2f19bcd373d75f6da4d82e3ca692c4c87b203025531488759ca0956c0f90f7ae36231f8ae6d1aace520c4c3352c102dcc123fb87cc048105033443c9c104cb1110110b5f8712da374bc68b9c2ce114db84e1c145772b54ad1dd572a9f3eaed536f4627305e03b3e184cc7154ed3920634ee3d16e0ca53a96504ffbf34554f7a2fdf104c13f82263ee663585c7e77bfc9dec7e3ded59c652ef4bc0a2b3383d5187488227b1e31bf93e63879ef771cf4fc5e205dc02368631d40f520 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0134Part00.lo_sum,
    Row0134Part01.lo_sum,
    Row0134Part02.lo_sum,
    Row0134Part03.lo_sum,
    Row0134Part04.lo_sum,
    Row0134Part05.lo_sum,
    Row0134Part06.lo_sum,
    Row0134Part07.lo_sum,
    Row0134Part08.lo_sum,
    Row0134Part09.lo_sum,
    Row0134Part10.lo_sum,
    Row0134Part11.lo_sum,
    Row0134Part12.lo_sum,
    Row0134Part13.lo_sum,
    Row0134Part14.lo_sum,
    Row0134Part15.lo_sum,
    Row0134Part16.lo_sum,
    Row0134Part17.lo_sum,
    Row0134Part18.lo_sum,
    Row0134Part19.lo_sum,
    Row0134Part20.lo_sum,
    Row0134Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0134Part00.hi⟩,
  ⟨highNodesPart01, Row0134Part01.hi⟩,
  ⟨highNodesPart02, Row0134Part02.hi⟩,
  ⟨highNodesPart03, Row0134Part03.hi⟩,
  ⟨highNodesPart04, Row0134Part04.hi⟩,
  ⟨highNodesPart05, Row0134Part05.hi⟩,
  ⟨highNodesPart06, Row0134Part06.hi⟩,
  ⟨highNodesPart07, Row0134Part07.hi⟩,
  ⟨highNodesPart08, Row0134Part08.hi⟩,
  ⟨highNodesPart09, Row0134Part09.hi⟩,
  ⟨highNodesPart10, Row0134Part10.hi⟩,
  ⟨highNodesPart11, Row0134Part11.hi⟩,
  ⟨highNodesPart12, Row0134Part12.hi⟩,
  ⟨highNodesPart13, Row0134Part13.hi⟩,
  ⟨highNodesPart14, Row0134Part14.hi⟩,
  ⟨highNodesPart15, Row0134Part15.hi⟩,
  ⟨highNodesPart16, Row0134Part16.hi⟩,
  ⟨highNodesPart17, Row0134Part17.hi⟩,
  ⟨highNodesPart18, Row0134Part18.hi⟩,
  ⟨highNodesPart19, Row0134Part19.hi⟩,
  ⟨highNodesPart20, Row0134Part20.hi⟩,
  ⟨highNodesPart21, Row0134Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd5c308157db49306a081e3dfcc387e6b56c69930d91f8709cc1eb48f86eff9ed414ef7500faa9525c15d3fa1fd8a22ab90d71d18b4c84ce83fde98e7b98d78745fafe097ffa3e10bb6dd11784233834a1daad7455b82c489fd10a6a1023709d0134eb93771d318830a22614541bbe12fd45e05161c7d0860841b331f0f4dc6c2b1ac00ba058ddf7699c0f79c4d0ac950d64cd8bf65d4dd787e568308650eaa0a741e8efb64181422f9f7326c51e9ccffa00d6f831bc7f998993f8e000d70c8507b2cb194153300729f8bb69c210ae2d0346f50600b36bd04e54c657b462f7f2b6c9a021fcd507d44140a23d588af64cbc10a5ef30afd2f19bcd373d75f6da4d82e3ca692c4c87b203025531488759ca0956c0f90f7ae36231f8ae6d1aace520c4c3352c102dcc123fb87cc048105033443c9c104cb1110110b5f8712da374bc68b9c2ce114db84e1c145772b54ad1dd572a9f3eaed536f4627305e03b3e184cc7154ed3920634ee3d16e0ca53a96504ffbf34554f7a2fdf104c13f82263ee663585c7e77bfc9dec7e3ded59c652ef4bc0a2b3383d5187488227b1e31bf93e63879ef771cf4fc5e205dc02368631d40f525 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0134Part00.hi_sum,
    Row0134Part01.hi_sum,
    Row0134Part02.hi_sum,
    Row0134Part03.hi_sum,
    Row0134Part04.hi_sum,
    Row0134Part05.hi_sum,
    Row0134Part06.hi_sum,
    Row0134Part07.hi_sum,
    Row0134Part08.hi_sum,
    Row0134Part09.hi_sum,
    Row0134Part10.hi_sum,
    Row0134Part11.hi_sum,
    Row0134Part12.hi_sum,
    Row0134Part13.hi_sum,
    Row0134Part14.hi_sum,
    Row0134Part15.hi_sum,
    Row0134Part16.hi_sum,
    Row0134Part17.hi_sum,
    Row0134Part18.hi_sum,
    Row0134Part19.hi_sum,
    Row0134Part20.hi_sum,
    Row0134Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (133 : Fin 1000) = true := by
  have hlo : (rowAt (133 : Fin 1000).val).lo = 0xd5c308157db49306a081e3dfcc387e6b56c69930d91f8709cc1eb48f86eff9ed414ef7500faa9525c15d3fa1fd8a22ab90d71d18b4c84ce83fde98e7b98d78745fafe097ffa3e10bb6dd11784233834a1daad7455b82c489fd10a6a1023709d0134eb93771d318830a22614541bbe12fd45e05161c7d0860841b331f0f4dc6c2b1ac00ba058ddf7699c0f79c4d0ac950d64cd8bf65d4dd787e568308650eaa0a741e8efb64181422f9f7326c51e9ccffa00d6f831bc7f998993f8e000d70c8507b2cb194153300729f8bb69c210ae2d0346f50600b36bd04e54c657b462f7f2b6c9a021fcd507d44140a23d588af64cbc10a5ef30afd2f19bcd373d75f6da4d82e3ca692c4c87b203025531488759ca0956c0f90f7ae36231f8ae6d1aace520c4c3352c102dcc123fb87cc048105033443c9c104cb1110110b5f8712da374bc68b9c2ce114db84e1c145772b54ad1dd572a9f3eaed536f4627305e03b3e184cc7154ed3920634ee3d16e0ca53a96504ffbf34554f7a2fdf104c13f82263ee663585c7e77bfc9dec7e3ded59c652ef4bc0a2b3383d5187488227b1e31bf93e63879ef771cf4fc5e205dc02368631d40f520 := by decide +kernel
  have hden : bracketDen (focusAt (133 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd5c308157db49306a081e3dfcc387e6b56c69930d91f8709cc1eb48f86eff9ed414ef7500faa9525c15d3fa1fd8a22ab90d71d18b4c84ce83fde98e7b98d78745fafe097ffa3e10bb6dd11784233834a1daad7455b82c489fd10a6a1023709d0134eb93771d318830a22614541bbe12fd45e05161c7d0860841b331f0f4dc6c2b1ac00ba058ddf7699c0f79c4d0ac950d64cd8bf65d4dd787e568308650eaa0a741e8efb64181422f9f7326c51e9ccffa00d6f831bc7f998993f8e000d70c8507b2cb194153300729f8bb69c210ae2d0346f50600b36bd04e54c657b462f7f2b6c9a021fcd507d44140a23d588af64cbc10a5ef30afd2f19bcd373d75f6da4d82e3ca692c4c87b203025531488759ca0956c0f90f7ae36231f8ae6d1aace520c4c3352c102dcc123fb87cc048105033443c9c104cb1110110b5f8712da374bc68b9c2ce114db84e1c145772b54ad1dd572a9f3eaed536f4627305e03b3e184cc7154ed3920634ee3d16e0ca53a96504ffbf34554f7a2fdf104c13f82263ee663585c7e77bfc9dec7e3ded59c652ef4bc0a2b3383d5187488227b1e31bf93e63879ef771cf4fc5e205dc02368631d40f520 : ℤ) + 5 = 0xd5c308157db49306a081e3dfcc387e6b56c69930d91f8709cc1eb48f86eff9ed414ef7500faa9525c15d3fa1fd8a22ab90d71d18b4c84ce83fde98e7b98d78745fafe097ffa3e10bb6dd11784233834a1daad7455b82c489fd10a6a1023709d0134eb93771d318830a22614541bbe12fd45e05161c7d0860841b331f0f4dc6c2b1ac00ba058ddf7699c0f79c4d0ac950d64cd8bf65d4dd787e568308650eaa0a741e8efb64181422f9f7326c51e9ccffa00d6f831bc7f998993f8e000d70c8507b2cb194153300729f8bb69c210ae2d0346f50600b36bd04e54c657b462f7f2b6c9a021fcd507d44140a23d588af64cbc10a5ef30afd2f19bcd373d75f6da4d82e3ca692c4c87b203025531488759ca0956c0f90f7ae36231f8ae6d1aace520c4c3352c102dcc123fb87cc048105033443c9c104cb1110110b5f8712da374bc68b9c2ce114db84e1c145772b54ad1dd572a9f3eaed536f4627305e03b3e184cc7154ed3920634ee3d16e0ca53a96504ffbf34554f7a2fdf104c13f82263ee663585c7e77bfc9dec7e3ded59c652ef4bc0a2b3383d5187488227b1e31bf93e63879ef771cf4fc5e205dc02368631d40f525 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0134 :
    betaHardy (catalogLo (133 : Fin 1000)) * betaHardy (catalogHi (133 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
