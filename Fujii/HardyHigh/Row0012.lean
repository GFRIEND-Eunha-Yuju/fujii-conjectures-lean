import Fujii.HardyHigh.Row0012Part00
import Fujii.HardyHigh.Row0012Part01
import Fujii.HardyHigh.Row0012Part02
import Fujii.HardyHigh.Row0012Part03
import Fujii.HardyHigh.Row0012Part04
import Fujii.HardyHigh.Row0012Part05
import Fujii.HardyHigh.Row0012Part06
import Fujii.HardyHigh.Row0012Part07
import Fujii.HardyHigh.Row0012Part08
import Fujii.HardyHigh.Row0012Part09
import Fujii.HardyHigh.Row0012Part10
import Fujii.HardyHigh.Row0012Part11
import Fujii.HardyHigh.Row0012Part12
import Fujii.HardyHigh.Row0012Part13
import Fujii.HardyHigh.Row0012Part14
import Fujii.HardyHigh.Row0012Part15
import Fujii.HardyHigh.Row0012Part16
import Fujii.HardyHigh.Row0012Part17
import Fujii.HardyHigh.Row0012Part18
import Fujii.HardyHigh.Row0012Part19
import Fujii.HardyHigh.Row0012Part20
import Fujii.HardyHigh.Row0012Part21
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
  ⟨highNodesPart00, Row0012Part00.lo⟩,
  ⟨highNodesPart01, Row0012Part01.lo⟩,
  ⟨highNodesPart02, Row0012Part02.lo⟩,
  ⟨highNodesPart03, Row0012Part03.lo⟩,
  ⟨highNodesPart04, Row0012Part04.lo⟩,
  ⟨highNodesPart05, Row0012Part05.lo⟩,
  ⟨highNodesPart06, Row0012Part06.lo⟩,
  ⟨highNodesPart07, Row0012Part07.lo⟩,
  ⟨highNodesPart08, Row0012Part08.lo⟩,
  ⟨highNodesPart09, Row0012Part09.lo⟩,
  ⟨highNodesPart10, Row0012Part10.lo⟩,
  ⟨highNodesPart11, Row0012Part11.lo⟩,
  ⟨highNodesPart12, Row0012Part12.lo⟩,
  ⟨highNodesPart13, Row0012Part13.lo⟩,
  ⟨highNodesPart14, Row0012Part14.lo⟩,
  ⟨highNodesPart15, Row0012Part15.lo⟩,
  ⟨highNodesPart16, Row0012Part16.lo⟩,
  ⟨highNodesPart17, Row0012Part17.lo⟩,
  ⟨highNodesPart18, Row0012Part18.lo⟩,
  ⟨highNodesPart19, Row0012Part19.lo⟩,
  ⟨highNodesPart20, Row0012Part20.lo⟩,
  ⟨highNodesPart21, Row0012Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x2233306a52a8fb4f55ae4c37e88d2577e936d91a44cc0ff144a1311cfcff224c2d54179e0f0f4d8cdc337597780bad17ce09ebb3ab61bb4c325e1346c14305b4d91901c816b6f0486fdb555ad3c5e49f8f5502277ce04475ca8a6456b07b5baacbc5b655c89cb0b02d28b073d4d50d3ff9185447a3d753bffbe1ce5a6589fc85f4d8df20f666bb247f17bc7cf7a0ad8870f457f1a97df9063fac8e63c75698ce8e79a57a791aa688ddbe443cd054f7e24b904eff157060fec23675eb35fa4c7f7dd74741cfc298a2a79a78d972e6adee60e4222e8ec562fd7ae16bc003c5e27e8099cbefbe94737f41e4ce88742330a61546c30a568297b6125d8a02f1a8853581d01ae520d3e043fd00b727d1b9e6789ae347a5c2b0426a38715643852b147fd474ce3c6434f1cd55e24c7b5cd350046ce389991482cfb323da60e89003d314ab83c87e53cbf6aa6d1c3b44523d33d625f60b479d6a686a2e4cf1233015eeb968d007c5689e1b01c49fedfed53ab9e25ff344c7c093161c5853d984295ffda4cbd5f738f405572ba90f1ebc930cb2ec189cce172f026ab6af2ef6fd6c7e21137cb46c282ffc9f471c27323162a1634b1a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0012Part00.lo_sum,
    Row0012Part01.lo_sum,
    Row0012Part02.lo_sum,
    Row0012Part03.lo_sum,
    Row0012Part04.lo_sum,
    Row0012Part05.lo_sum,
    Row0012Part06.lo_sum,
    Row0012Part07.lo_sum,
    Row0012Part08.lo_sum,
    Row0012Part09.lo_sum,
    Row0012Part10.lo_sum,
    Row0012Part11.lo_sum,
    Row0012Part12.lo_sum,
    Row0012Part13.lo_sum,
    Row0012Part14.lo_sum,
    Row0012Part15.lo_sum,
    Row0012Part16.lo_sum,
    Row0012Part17.lo_sum,
    Row0012Part18.lo_sum,
    Row0012Part19.lo_sum,
    Row0012Part20.lo_sum,
    Row0012Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0012Part00.hi⟩,
  ⟨highNodesPart01, Row0012Part01.hi⟩,
  ⟨highNodesPart02, Row0012Part02.hi⟩,
  ⟨highNodesPart03, Row0012Part03.hi⟩,
  ⟨highNodesPart04, Row0012Part04.hi⟩,
  ⟨highNodesPart05, Row0012Part05.hi⟩,
  ⟨highNodesPart06, Row0012Part06.hi⟩,
  ⟨highNodesPart07, Row0012Part07.hi⟩,
  ⟨highNodesPart08, Row0012Part08.hi⟩,
  ⟨highNodesPart09, Row0012Part09.hi⟩,
  ⟨highNodesPart10, Row0012Part10.hi⟩,
  ⟨highNodesPart11, Row0012Part11.hi⟩,
  ⟨highNodesPart12, Row0012Part12.hi⟩,
  ⟨highNodesPart13, Row0012Part13.hi⟩,
  ⟨highNodesPart14, Row0012Part14.hi⟩,
  ⟨highNodesPart15, Row0012Part15.hi⟩,
  ⟨highNodesPart16, Row0012Part16.hi⟩,
  ⟨highNodesPart17, Row0012Part17.hi⟩,
  ⟨highNodesPart18, Row0012Part18.hi⟩,
  ⟨highNodesPart19, Row0012Part19.hi⟩,
  ⟨highNodesPart20, Row0012Part20.hi⟩,
  ⟨highNodesPart21, Row0012Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x2233306a52a8fb4f55ae4c37e88d2577e936d91a44cc0ff144a1311cfcff224c2d54179e0f0f4d8cdc337597780bad17ce09ebb3ab61bb4c325e1346c14305b4d91901c816b6f0486fdb555ad3c5e49f8f5502277ce04475ca8a6456b07b5baacbc5b655c89cb0b02d28b073d4d50d3ff9185447a3d753bffbe1ce5a6589fc85f4d8df20f666bb247f17bc7cf7a0ad8870f457f1a97df9063fac8e63c75698ce8e79a57a791aa688ddbe443cd054f7e24b904eff157060fec23675eb35fa4c7f7dd74741cfc298a2a79a78d972e6adee60e4222e8ec562fd7ae16bc003c5e27e8099cbefbe94737f41e4ce88742330a61546c30a568297b6125d8a02f1a8853581d01ae520d3e043fd00b727d1b9e6789ae347a5c2b0426a38715643852b147fd474ce3c6434f1cd55e24c7b5cd350046ce389991482cfb323da60e89003d314ab83c87e53cbf6aa6d1c3b44523d33d625f60b479d6a686a2e4cf1233015eeb968d007c5689e1b01c49fedfed53ab9e25ff344c7c093161c5853d984295ffda4cbd5f738f405572ba90f1ebc930cb2ec189cce172f026ab6af2ef6fd6c7e21137cb46c282ffc9f471c27323162a1634b1f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0012Part00.hi_sum,
    Row0012Part01.hi_sum,
    Row0012Part02.hi_sum,
    Row0012Part03.hi_sum,
    Row0012Part04.hi_sum,
    Row0012Part05.hi_sum,
    Row0012Part06.hi_sum,
    Row0012Part07.hi_sum,
    Row0012Part08.hi_sum,
    Row0012Part09.hi_sum,
    Row0012Part10.hi_sum,
    Row0012Part11.hi_sum,
    Row0012Part12.hi_sum,
    Row0012Part13.hi_sum,
    Row0012Part14.hi_sum,
    Row0012Part15.hi_sum,
    Row0012Part16.hi_sum,
    Row0012Part17.hi_sum,
    Row0012Part18.hi_sum,
    Row0012Part19.hi_sum,
    Row0012Part20.hi_sum,
    Row0012Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (11 : Fin 1000) = true := by
  have hlo : (rowAt (11 : Fin 1000).val).lo = 0x2233306a52a8fb4f55ae4c37e88d2577e936d91a44cc0ff144a1311cfcff224c2d54179e0f0f4d8cdc337597780bad17ce09ebb3ab61bb4c325e1346c14305b4d91901c816b6f0486fdb555ad3c5e49f8f5502277ce04475ca8a6456b07b5baacbc5b655c89cb0b02d28b073d4d50d3ff9185447a3d753bffbe1ce5a6589fc85f4d8df20f666bb247f17bc7cf7a0ad8870f457f1a97df9063fac8e63c75698ce8e79a57a791aa688ddbe443cd054f7e24b904eff157060fec23675eb35fa4c7f7dd74741cfc298a2a79a78d972e6adee60e4222e8ec562fd7ae16bc003c5e27e8099cbefbe94737f41e4ce88742330a61546c30a568297b6125d8a02f1a8853581d01ae520d3e043fd00b727d1b9e6789ae347a5c2b0426a38715643852b147fd474ce3c6434f1cd55e24c7b5cd350046ce389991482cfb323da60e89003d314ab83c87e53cbf6aa6d1c3b44523d33d625f60b479d6a686a2e4cf1233015eeb968d007c5689e1b01c49fedfed53ab9e25ff344c7c093161c5853d984295ffda4cbd5f738f405572ba90f1ebc930cb2ec189cce172f026ab6af2ef6fd6c7e21137cb46c282ffc9f471c27323162a1634b1a := by decide +kernel
  have hden : bracketDen (focusAt (11 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x2233306a52a8fb4f55ae4c37e88d2577e936d91a44cc0ff144a1311cfcff224c2d54179e0f0f4d8cdc337597780bad17ce09ebb3ab61bb4c325e1346c14305b4d91901c816b6f0486fdb555ad3c5e49f8f5502277ce04475ca8a6456b07b5baacbc5b655c89cb0b02d28b073d4d50d3ff9185447a3d753bffbe1ce5a6589fc85f4d8df20f666bb247f17bc7cf7a0ad8870f457f1a97df9063fac8e63c75698ce8e79a57a791aa688ddbe443cd054f7e24b904eff157060fec23675eb35fa4c7f7dd74741cfc298a2a79a78d972e6adee60e4222e8ec562fd7ae16bc003c5e27e8099cbefbe94737f41e4ce88742330a61546c30a568297b6125d8a02f1a8853581d01ae520d3e043fd00b727d1b9e6789ae347a5c2b0426a38715643852b147fd474ce3c6434f1cd55e24c7b5cd350046ce389991482cfb323da60e89003d314ab83c87e53cbf6aa6d1c3b44523d33d625f60b479d6a686a2e4cf1233015eeb968d007c5689e1b01c49fedfed53ab9e25ff344c7c093161c5853d984295ffda4cbd5f738f405572ba90f1ebc930cb2ec189cce172f026ab6af2ef6fd6c7e21137cb46c282ffc9f471c27323162a1634b1a : ℤ) + 5 = 0x2233306a52a8fb4f55ae4c37e88d2577e936d91a44cc0ff144a1311cfcff224c2d54179e0f0f4d8cdc337597780bad17ce09ebb3ab61bb4c325e1346c14305b4d91901c816b6f0486fdb555ad3c5e49f8f5502277ce04475ca8a6456b07b5baacbc5b655c89cb0b02d28b073d4d50d3ff9185447a3d753bffbe1ce5a6589fc85f4d8df20f666bb247f17bc7cf7a0ad8870f457f1a97df9063fac8e63c75698ce8e79a57a791aa688ddbe443cd054f7e24b904eff157060fec23675eb35fa4c7f7dd74741cfc298a2a79a78d972e6adee60e4222e8ec562fd7ae16bc003c5e27e8099cbefbe94737f41e4ce88742330a61546c30a568297b6125d8a02f1a8853581d01ae520d3e043fd00b727d1b9e6789ae347a5c2b0426a38715643852b147fd474ce3c6434f1cd55e24c7b5cd350046ce389991482cfb323da60e89003d314ab83c87e53cbf6aa6d1c3b44523d33d625f60b479d6a686a2e4cf1233015eeb968d007c5689e1b01c49fedfed53ab9e25ff344c7c093161c5853d984295ffda4cbd5f738f405572ba90f1ebc930cb2ec189cce172f026ab6af2ef6fd6c7e21137cb46c282ffc9f471c27323162a1634b1f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0012 :
    betaHardy (catalogLo (11 : Fin 1000)) * betaHardy (catalogHi (11 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
