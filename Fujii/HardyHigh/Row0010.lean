import Fujii.HardyHigh.Row0010Part00
import Fujii.HardyHigh.Row0010Part01
import Fujii.HardyHigh.Row0010Part02
import Fujii.HardyHigh.Row0010Part03
import Fujii.HardyHigh.Row0010Part04
import Fujii.HardyHigh.Row0010Part05
import Fujii.HardyHigh.Row0010Part06
import Fujii.HardyHigh.Row0010Part07
import Fujii.HardyHigh.Row0010Part08
import Fujii.HardyHigh.Row0010Part09
import Fujii.HardyHigh.Row0010Part10
import Fujii.HardyHigh.Row0010Part11
import Fujii.HardyHigh.Row0010Part12
import Fujii.HardyHigh.Row0010Part13
import Fujii.HardyHigh.Row0010Part14
import Fujii.HardyHigh.Row0010Part15
import Fujii.HardyHigh.Row0010Part16
import Fujii.HardyHigh.Row0010Part17
import Fujii.HardyHigh.Row0010Part18
import Fujii.HardyHigh.Row0010Part19
import Fujii.HardyHigh.Row0010Part20
import Fujii.HardyHigh.Row0010Part21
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
  ⟨highNodesPart00, Row0010Part00.lo⟩,
  ⟨highNodesPart01, Row0010Part01.lo⟩,
  ⟨highNodesPart02, Row0010Part02.lo⟩,
  ⟨highNodesPart03, Row0010Part03.lo⟩,
  ⟨highNodesPart04, Row0010Part04.lo⟩,
  ⟨highNodesPart05, Row0010Part05.lo⟩,
  ⟨highNodesPart06, Row0010Part06.lo⟩,
  ⟨highNodesPart07, Row0010Part07.lo⟩,
  ⟨highNodesPart08, Row0010Part08.lo⟩,
  ⟨highNodesPart09, Row0010Part09.lo⟩,
  ⟨highNodesPart10, Row0010Part10.lo⟩,
  ⟨highNodesPart11, Row0010Part11.lo⟩,
  ⟨highNodesPart12, Row0010Part12.lo⟩,
  ⟨highNodesPart13, Row0010Part13.lo⟩,
  ⟨highNodesPart14, Row0010Part14.lo⟩,
  ⟨highNodesPart15, Row0010Part15.lo⟩,
  ⟨highNodesPart16, Row0010Part16.lo⟩,
  ⟨highNodesPart17, Row0010Part17.lo⟩,
  ⟨highNodesPart18, Row0010Part18.lo⟩,
  ⟨highNodesPart19, Row0010Part19.lo⟩,
  ⟨highNodesPart20, Row0010Part20.lo⟩,
  ⟨highNodesPart21, Row0010Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x1da808c8644b768ce7b3acfc374ec36064a8f344b17d4548ffbd5130e6d657f804e7f32c23c7431fd7b0b46442373df1cb671edae79d1e7887494f6d66355db97d6d0c7bc0d7ddac948198884f8cd66754cd03a9dc051238427c803f4f59c297e5d2b07f474ade07ff7e6bb15acacc6f9a486a245b4ba0d84544adf9dc7aaca2dfa851d9fa9fbdecb3f8e449c43783af79aa7135aa441f30f5874fc3fdc34ae59f6c30e9fa4ec2ddf6dc736d8a2fb2ccb682029224f0a78316770d49cadeaa0e9b1898a64977198ae860e864f058aaca6bdf4664f99a8c24461414cc32b1296967304801d9c2ae9a89e5a26a72bad0f5961cf7ae6968194c21969ac9ef50b7dddde1d424bee2cbbc16abb49d184c96faeb99a4322b503b4ddb6c4cbf694f118dcb886b658382f59804dc841afe0c90f185149d1ec5d8ea851f0a898b5c3c76db36cee7d4d744095600b430e64a891559b98e0aa0af921a886045b4894234f5d8d12b6e2c46c871e79d61946d0ee2a51e8bb810e3ebf23cec5d7a8603bbaf5bce17505a20742d80413ca0bbe8223284ff5a4121630a6c2821b2196f702bf4e37720b19f6afe67633af0b772e778982b47bd (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0010Part00.lo_sum,
    Row0010Part01.lo_sum,
    Row0010Part02.lo_sum,
    Row0010Part03.lo_sum,
    Row0010Part04.lo_sum,
    Row0010Part05.lo_sum,
    Row0010Part06.lo_sum,
    Row0010Part07.lo_sum,
    Row0010Part08.lo_sum,
    Row0010Part09.lo_sum,
    Row0010Part10.lo_sum,
    Row0010Part11.lo_sum,
    Row0010Part12.lo_sum,
    Row0010Part13.lo_sum,
    Row0010Part14.lo_sum,
    Row0010Part15.lo_sum,
    Row0010Part16.lo_sum,
    Row0010Part17.lo_sum,
    Row0010Part18.lo_sum,
    Row0010Part19.lo_sum,
    Row0010Part20.lo_sum,
    Row0010Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0010Part00.hi⟩,
  ⟨highNodesPart01, Row0010Part01.hi⟩,
  ⟨highNodesPart02, Row0010Part02.hi⟩,
  ⟨highNodesPart03, Row0010Part03.hi⟩,
  ⟨highNodesPart04, Row0010Part04.hi⟩,
  ⟨highNodesPart05, Row0010Part05.hi⟩,
  ⟨highNodesPart06, Row0010Part06.hi⟩,
  ⟨highNodesPart07, Row0010Part07.hi⟩,
  ⟨highNodesPart08, Row0010Part08.hi⟩,
  ⟨highNodesPart09, Row0010Part09.hi⟩,
  ⟨highNodesPart10, Row0010Part10.hi⟩,
  ⟨highNodesPart11, Row0010Part11.hi⟩,
  ⟨highNodesPart12, Row0010Part12.hi⟩,
  ⟨highNodesPart13, Row0010Part13.hi⟩,
  ⟨highNodesPart14, Row0010Part14.hi⟩,
  ⟨highNodesPart15, Row0010Part15.hi⟩,
  ⟨highNodesPart16, Row0010Part16.hi⟩,
  ⟨highNodesPart17, Row0010Part17.hi⟩,
  ⟨highNodesPart18, Row0010Part18.hi⟩,
  ⟨highNodesPart19, Row0010Part19.hi⟩,
  ⟨highNodesPart20, Row0010Part20.hi⟩,
  ⟨highNodesPart21, Row0010Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x1da808c8644b768ce7b3acfc374ec36064a8f344b17d4548ffbd5130e6d657f804e7f32c23c7431fd7b0b46442373df1cb671edae79d1e7887494f6d66355db97d6d0c7bc0d7ddac948198884f8cd66754cd03a9dc051238427c803f4f59c297e5d2b07f474ade07ff7e6bb15acacc6f9a486a245b4ba0d84544adf9dc7aaca2dfa851d9fa9fbdecb3f8e449c43783af79aa7135aa441f30f5874fc3fdc34ae59f6c30e9fa4ec2ddf6dc736d8a2fb2ccb682029224f0a78316770d49cadeaa0e9b1898a64977198ae860e864f058aaca6bdf4664f99a8c24461414cc32b1296967304801d9c2ae9a89e5a26a72bad0f5961cf7ae6968194c21969ac9ef50b7dddde1d424bee2cbbc16abb49d184c96faeb99a4322b503b4ddb6c4cbf694f118dcb886b658382f59804dc841afe0c90f185149d1ec5d8ea851f0a898b5c3c76db36cee7d4d744095600b430e64a891559b98e0aa0af921a886045b4894234f5d8d12b6e2c46c871e79d61946d0ee2a51e8bb810e3ebf23cec5d7a8603bbaf5bce17505a20742d80413ca0bbe8223284ff5a4121630a6c2821b2196f702bf4e37720b19f6afe67633af0b772e778982b47c2 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0010Part00.hi_sum,
    Row0010Part01.hi_sum,
    Row0010Part02.hi_sum,
    Row0010Part03.hi_sum,
    Row0010Part04.hi_sum,
    Row0010Part05.hi_sum,
    Row0010Part06.hi_sum,
    Row0010Part07.hi_sum,
    Row0010Part08.hi_sum,
    Row0010Part09.hi_sum,
    Row0010Part10.hi_sum,
    Row0010Part11.hi_sum,
    Row0010Part12.hi_sum,
    Row0010Part13.hi_sum,
    Row0010Part14.hi_sum,
    Row0010Part15.hi_sum,
    Row0010Part16.hi_sum,
    Row0010Part17.hi_sum,
    Row0010Part18.hi_sum,
    Row0010Part19.hi_sum,
    Row0010Part20.hi_sum,
    Row0010Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (9 : Fin 1000) = true := by
  have hlo : (rowAt (9 : Fin 1000).val).lo = 0x1da808c8644b768ce7b3acfc374ec36064a8f344b17d4548ffbd5130e6d657f804e7f32c23c7431fd7b0b46442373df1cb671edae79d1e7887494f6d66355db97d6d0c7bc0d7ddac948198884f8cd66754cd03a9dc051238427c803f4f59c297e5d2b07f474ade07ff7e6bb15acacc6f9a486a245b4ba0d84544adf9dc7aaca2dfa851d9fa9fbdecb3f8e449c43783af79aa7135aa441f30f5874fc3fdc34ae59f6c30e9fa4ec2ddf6dc736d8a2fb2ccb682029224f0a78316770d49cadeaa0e9b1898a64977198ae860e864f058aaca6bdf4664f99a8c24461414cc32b1296967304801d9c2ae9a89e5a26a72bad0f5961cf7ae6968194c21969ac9ef50b7dddde1d424bee2cbbc16abb49d184c96faeb99a4322b503b4ddb6c4cbf694f118dcb886b658382f59804dc841afe0c90f185149d1ec5d8ea851f0a898b5c3c76db36cee7d4d744095600b430e64a891559b98e0aa0af921a886045b4894234f5d8d12b6e2c46c871e79d61946d0ee2a51e8bb810e3ebf23cec5d7a8603bbaf5bce17505a20742d80413ca0bbe8223284ff5a4121630a6c2821b2196f702bf4e37720b19f6afe67633af0b772e778982b47bd := by decide +kernel
  have hden : bracketDen (focusAt (9 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x1da808c8644b768ce7b3acfc374ec36064a8f344b17d4548ffbd5130e6d657f804e7f32c23c7431fd7b0b46442373df1cb671edae79d1e7887494f6d66355db97d6d0c7bc0d7ddac948198884f8cd66754cd03a9dc051238427c803f4f59c297e5d2b07f474ade07ff7e6bb15acacc6f9a486a245b4ba0d84544adf9dc7aaca2dfa851d9fa9fbdecb3f8e449c43783af79aa7135aa441f30f5874fc3fdc34ae59f6c30e9fa4ec2ddf6dc736d8a2fb2ccb682029224f0a78316770d49cadeaa0e9b1898a64977198ae860e864f058aaca6bdf4664f99a8c24461414cc32b1296967304801d9c2ae9a89e5a26a72bad0f5961cf7ae6968194c21969ac9ef50b7dddde1d424bee2cbbc16abb49d184c96faeb99a4322b503b4ddb6c4cbf694f118dcb886b658382f59804dc841afe0c90f185149d1ec5d8ea851f0a898b5c3c76db36cee7d4d744095600b430e64a891559b98e0aa0af921a886045b4894234f5d8d12b6e2c46c871e79d61946d0ee2a51e8bb810e3ebf23cec5d7a8603bbaf5bce17505a20742d80413ca0bbe8223284ff5a4121630a6c2821b2196f702bf4e37720b19f6afe67633af0b772e778982b47bd : ℤ) + 5 = 0x1da808c8644b768ce7b3acfc374ec36064a8f344b17d4548ffbd5130e6d657f804e7f32c23c7431fd7b0b46442373df1cb671edae79d1e7887494f6d66355db97d6d0c7bc0d7ddac948198884f8cd66754cd03a9dc051238427c803f4f59c297e5d2b07f474ade07ff7e6bb15acacc6f9a486a245b4ba0d84544adf9dc7aaca2dfa851d9fa9fbdecb3f8e449c43783af79aa7135aa441f30f5874fc3fdc34ae59f6c30e9fa4ec2ddf6dc736d8a2fb2ccb682029224f0a78316770d49cadeaa0e9b1898a64977198ae860e864f058aaca6bdf4664f99a8c24461414cc32b1296967304801d9c2ae9a89e5a26a72bad0f5961cf7ae6968194c21969ac9ef50b7dddde1d424bee2cbbc16abb49d184c96faeb99a4322b503b4ddb6c4cbf694f118dcb886b658382f59804dc841afe0c90f185149d1ec5d8ea851f0a898b5c3c76db36cee7d4d744095600b430e64a891559b98e0aa0af921a886045b4894234f5d8d12b6e2c46c871e79d61946d0ee2a51e8bb810e3ebf23cec5d7a8603bbaf5bce17505a20742d80413ca0bbe8223284ff5a4121630a6c2821b2196f702bf4e37720b19f6afe67633af0b772e778982b47c2 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0010 :
    betaHardy (catalogLo (9 : Fin 1000)) * betaHardy (catalogHi (9 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
