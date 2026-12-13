import Fujii.HardyHigh.Row0133Part00
import Fujii.HardyHigh.Row0133Part01
import Fujii.HardyHigh.Row0133Part02
import Fujii.HardyHigh.Row0133Part03
import Fujii.HardyHigh.Row0133Part04
import Fujii.HardyHigh.Row0133Part05
import Fujii.HardyHigh.Row0133Part06
import Fujii.HardyHigh.Row0133Part07
import Fujii.HardyHigh.Row0133Part08
import Fujii.HardyHigh.Row0133Part09
import Fujii.HardyHigh.Row0133Part10
import Fujii.HardyHigh.Row0133Part11
import Fujii.HardyHigh.Row0133Part12
import Fujii.HardyHigh.Row0133Part13
import Fujii.HardyHigh.Row0133Part14
import Fujii.HardyHigh.Row0133Part15
import Fujii.HardyHigh.Row0133Part16
import Fujii.HardyHigh.Row0133Part17
import Fujii.HardyHigh.Row0133Part18
import Fujii.HardyHigh.Row0133Part19
import Fujii.HardyHigh.Row0133Part20
import Fujii.HardyHigh.Row0133Part21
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
  ⟨highNodesPart00, Row0133Part00.lo⟩,
  ⟨highNodesPart01, Row0133Part01.lo⟩,
  ⟨highNodesPart02, Row0133Part02.lo⟩,
  ⟨highNodesPart03, Row0133Part03.lo⟩,
  ⟨highNodesPart04, Row0133Part04.lo⟩,
  ⟨highNodesPart05, Row0133Part05.lo⟩,
  ⟨highNodesPart06, Row0133Part06.lo⟩,
  ⟨highNodesPart07, Row0133Part07.lo⟩,
  ⟨highNodesPart08, Row0133Part08.lo⟩,
  ⟨highNodesPart09, Row0133Part09.lo⟩,
  ⟨highNodesPart10, Row0133Part10.lo⟩,
  ⟨highNodesPart11, Row0133Part11.lo⟩,
  ⟨highNodesPart12, Row0133Part12.lo⟩,
  ⟨highNodesPart13, Row0133Part13.lo⟩,
  ⟨highNodesPart14, Row0133Part14.lo⟩,
  ⟨highNodesPart15, Row0133Part15.lo⟩,
  ⟨highNodesPart16, Row0133Part16.lo⟩,
  ⟨highNodesPart17, Row0133Part17.lo⟩,
  ⟨highNodesPart18, Row0133Part18.lo⟩,
  ⟨highNodesPart19, Row0133Part19.lo⟩,
  ⟨highNodesPart20, Row0133Part20.lo⟩,
  ⟨highNodesPart21, Row0133Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd489a0a5c66a2db47346be507231ebe55cae2e6b2a2a9c2d2f54ac46f5be9f1409152b7f516ab1faadc51300e16f4bddd9309504a5ef0039d5845b38c32c166bad63dd0d1c075c9c606cd9ced6b93a95fa3cf310d16fa904a4d85f276b7abfce805f47849224903aeb904d148ffe054edd67b924ab943c8e5543afb2a60d42cee2b0cf1392914896d0127a8a4014faa56db6096b683a407b274e0c2c2c2f4aa10b9e3c17fb4a19929f4636b97dacf3a3befcc2836e6ff1b515f6751dbcede3635b5bbf4745ea2a009c2fd3de19f04bec339794f6861a8e133f4347ad05a48da929c26ded15e4acb6bd244d4f5bad61e747470333464d86e7fc2cdc3df75ee22a6b9633f80e6405c3290e6282a4f5e9b49f230a42b9e87f9d9d7102b62bcd59bd2645df3b556080f441b775e9f74756dc307f24bb8192b4188b979439843601e9fcce10a9dc6603f49bf89b3bcd471c50b4c4ab26eb18f114ef887532af8079cef19078168d40483823ddc4000607f59c3cd44385949885657be8523e9e09e1bd96a7d9a5dd5ed533834ec68ecf341dece25b320f7917fb0c6eee4cf2c155701c8994d02d78f7b56e14f5d144964adc2601 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0133Part00.lo_sum,
    Row0133Part01.lo_sum,
    Row0133Part02.lo_sum,
    Row0133Part03.lo_sum,
    Row0133Part04.lo_sum,
    Row0133Part05.lo_sum,
    Row0133Part06.lo_sum,
    Row0133Part07.lo_sum,
    Row0133Part08.lo_sum,
    Row0133Part09.lo_sum,
    Row0133Part10.lo_sum,
    Row0133Part11.lo_sum,
    Row0133Part12.lo_sum,
    Row0133Part13.lo_sum,
    Row0133Part14.lo_sum,
    Row0133Part15.lo_sum,
    Row0133Part16.lo_sum,
    Row0133Part17.lo_sum,
    Row0133Part18.lo_sum,
    Row0133Part19.lo_sum,
    Row0133Part20.lo_sum,
    Row0133Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0133Part00.hi⟩,
  ⟨highNodesPart01, Row0133Part01.hi⟩,
  ⟨highNodesPart02, Row0133Part02.hi⟩,
  ⟨highNodesPart03, Row0133Part03.hi⟩,
  ⟨highNodesPart04, Row0133Part04.hi⟩,
  ⟨highNodesPart05, Row0133Part05.hi⟩,
  ⟨highNodesPart06, Row0133Part06.hi⟩,
  ⟨highNodesPart07, Row0133Part07.hi⟩,
  ⟨highNodesPart08, Row0133Part08.hi⟩,
  ⟨highNodesPart09, Row0133Part09.hi⟩,
  ⟨highNodesPart10, Row0133Part10.hi⟩,
  ⟨highNodesPart11, Row0133Part11.hi⟩,
  ⟨highNodesPart12, Row0133Part12.hi⟩,
  ⟨highNodesPart13, Row0133Part13.hi⟩,
  ⟨highNodesPart14, Row0133Part14.hi⟩,
  ⟨highNodesPart15, Row0133Part15.hi⟩,
  ⟨highNodesPart16, Row0133Part16.hi⟩,
  ⟨highNodesPart17, Row0133Part17.hi⟩,
  ⟨highNodesPart18, Row0133Part18.hi⟩,
  ⟨highNodesPart19, Row0133Part19.hi⟩,
  ⟨highNodesPart20, Row0133Part20.hi⟩,
  ⟨highNodesPart21, Row0133Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd489a0a5c66a2db47346be507231ebe55cae2e6b2a2a9c2d2f54ac46f5be9f1409152b7f516ab1faadc51300e16f4bddd9309504a5ef0039d5845b38c32c166bad63dd0d1c075c9c606cd9ced6b93a95fa3cf310d16fa904a4d85f276b7abfce805f47849224903aeb904d148ffe054edd67b924ab943c8e5543afb2a60d42cee2b0cf1392914896d0127a8a4014faa56db6096b683a407b274e0c2c2c2f4aa10b9e3c17fb4a19929f4636b97dacf3a3befcc2836e6ff1b515f6751dbcede3635b5bbf4745ea2a009c2fd3de19f04bec339794f6861a8e133f4347ad05a48da929c26ded15e4acb6bd244d4f5bad61e747470333464d86e7fc2cdc3df75ee22a6b9633f80e6405c3290e6282a4f5e9b49f230a42b9e87f9d9d7102b62bcd59bd2645df3b556080f441b775e9f74756dc307f24bb8192b4188b979439843601e9fcce10a9dc6603f49bf89b3bcd471c50b4c4ab26eb18f114ef887532af8079cef19078168d40483823ddc4000607f59c3cd44385949885657be8523e9e09e1bd96a7d9a5dd5ed533834ec68ecf341dece25b320f7917fb0c6eee4cf2c155701c8994d02d78f7b56e14f5d144964adc2606 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0133Part00.hi_sum,
    Row0133Part01.hi_sum,
    Row0133Part02.hi_sum,
    Row0133Part03.hi_sum,
    Row0133Part04.hi_sum,
    Row0133Part05.hi_sum,
    Row0133Part06.hi_sum,
    Row0133Part07.hi_sum,
    Row0133Part08.hi_sum,
    Row0133Part09.hi_sum,
    Row0133Part10.hi_sum,
    Row0133Part11.hi_sum,
    Row0133Part12.hi_sum,
    Row0133Part13.hi_sum,
    Row0133Part14.hi_sum,
    Row0133Part15.hi_sum,
    Row0133Part16.hi_sum,
    Row0133Part17.hi_sum,
    Row0133Part18.hi_sum,
    Row0133Part19.hi_sum,
    Row0133Part20.hi_sum,
    Row0133Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (132 : Fin 1000) = true := by
  have hlo : (rowAt (132 : Fin 1000).val).lo = 0xd489a0a5c66a2db47346be507231ebe55cae2e6b2a2a9c2d2f54ac46f5be9f1409152b7f516ab1faadc51300e16f4bddd9309504a5ef0039d5845b38c32c166bad63dd0d1c075c9c606cd9ced6b93a95fa3cf310d16fa904a4d85f276b7abfce805f47849224903aeb904d148ffe054edd67b924ab943c8e5543afb2a60d42cee2b0cf1392914896d0127a8a4014faa56db6096b683a407b274e0c2c2c2f4aa10b9e3c17fb4a19929f4636b97dacf3a3befcc2836e6ff1b515f6751dbcede3635b5bbf4745ea2a009c2fd3de19f04bec339794f6861a8e133f4347ad05a48da929c26ded15e4acb6bd244d4f5bad61e747470333464d86e7fc2cdc3df75ee22a6b9633f80e6405c3290e6282a4f5e9b49f230a42b9e87f9d9d7102b62bcd59bd2645df3b556080f441b775e9f74756dc307f24bb8192b4188b979439843601e9fcce10a9dc6603f49bf89b3bcd471c50b4c4ab26eb18f114ef887532af8079cef19078168d40483823ddc4000607f59c3cd44385949885657be8523e9e09e1bd96a7d9a5dd5ed533834ec68ecf341dece25b320f7917fb0c6eee4cf2c155701c8994d02d78f7b56e14f5d144964adc2601 := by decide +kernel
  have hden : bracketDen (focusAt (132 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd489a0a5c66a2db47346be507231ebe55cae2e6b2a2a9c2d2f54ac46f5be9f1409152b7f516ab1faadc51300e16f4bddd9309504a5ef0039d5845b38c32c166bad63dd0d1c075c9c606cd9ced6b93a95fa3cf310d16fa904a4d85f276b7abfce805f47849224903aeb904d148ffe054edd67b924ab943c8e5543afb2a60d42cee2b0cf1392914896d0127a8a4014faa56db6096b683a407b274e0c2c2c2f4aa10b9e3c17fb4a19929f4636b97dacf3a3befcc2836e6ff1b515f6751dbcede3635b5bbf4745ea2a009c2fd3de19f04bec339794f6861a8e133f4347ad05a48da929c26ded15e4acb6bd244d4f5bad61e747470333464d86e7fc2cdc3df75ee22a6b9633f80e6405c3290e6282a4f5e9b49f230a42b9e87f9d9d7102b62bcd59bd2645df3b556080f441b775e9f74756dc307f24bb8192b4188b979439843601e9fcce10a9dc6603f49bf89b3bcd471c50b4c4ab26eb18f114ef887532af8079cef19078168d40483823ddc4000607f59c3cd44385949885657be8523e9e09e1bd96a7d9a5dd5ed533834ec68ecf341dece25b320f7917fb0c6eee4cf2c155701c8994d02d78f7b56e14f5d144964adc2601 : ℤ) + 5 = 0xd489a0a5c66a2db47346be507231ebe55cae2e6b2a2a9c2d2f54ac46f5be9f1409152b7f516ab1faadc51300e16f4bddd9309504a5ef0039d5845b38c32c166bad63dd0d1c075c9c606cd9ced6b93a95fa3cf310d16fa904a4d85f276b7abfce805f47849224903aeb904d148ffe054edd67b924ab943c8e5543afb2a60d42cee2b0cf1392914896d0127a8a4014faa56db6096b683a407b274e0c2c2c2f4aa10b9e3c17fb4a19929f4636b97dacf3a3befcc2836e6ff1b515f6751dbcede3635b5bbf4745ea2a009c2fd3de19f04bec339794f6861a8e133f4347ad05a48da929c26ded15e4acb6bd244d4f5bad61e747470333464d86e7fc2cdc3df75ee22a6b9633f80e6405c3290e6282a4f5e9b49f230a42b9e87f9d9d7102b62bcd59bd2645df3b556080f441b775e9f74756dc307f24bb8192b4188b979439843601e9fcce10a9dc6603f49bf89b3bcd471c50b4c4ab26eb18f114ef887532af8079cef19078168d40483823ddc4000607f59c3cd44385949885657be8523e9e09e1bd96a7d9a5dd5ed533834ec68ecf341dece25b320f7917fb0c6eee4cf2c155701c8994d02d78f7b56e14f5d144964adc2606 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0133 :
    betaHardy (catalogLo (132 : Fin 1000)) * betaHardy (catalogHi (132 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
