import Fujii.HardyHigh.Row0046Part00
import Fujii.HardyHigh.Row0046Part01
import Fujii.HardyHigh.Row0046Part02
import Fujii.HardyHigh.Row0046Part03
import Fujii.HardyHigh.Row0046Part04
import Fujii.HardyHigh.Row0046Part05
import Fujii.HardyHigh.Row0046Part06
import Fujii.HardyHigh.Row0046Part07
import Fujii.HardyHigh.Row0046Part08
import Fujii.HardyHigh.Row0046Part09
import Fujii.HardyHigh.Row0046Part10
import Fujii.HardyHigh.Row0046Part11
import Fujii.HardyHigh.Row0046Part12
import Fujii.HardyHigh.Row0046Part13
import Fujii.HardyHigh.Row0046Part14
import Fujii.HardyHigh.Row0046Part15
import Fujii.HardyHigh.Row0046Part16
import Fujii.HardyHigh.Row0046Part17
import Fujii.HardyHigh.Row0046Part18
import Fujii.HardyHigh.Row0046Part19
import Fujii.HardyHigh.Row0046Part20
import Fujii.HardyHigh.Row0046Part21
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
  ⟨highNodesPart00, Row0046Part00.lo⟩,
  ⟨highNodesPart01, Row0046Part01.lo⟩,
  ⟨highNodesPart02, Row0046Part02.lo⟩,
  ⟨highNodesPart03, Row0046Part03.lo⟩,
  ⟨highNodesPart04, Row0046Part04.lo⟩,
  ⟨highNodesPart05, Row0046Part05.lo⟩,
  ⟨highNodesPart06, Row0046Part06.lo⟩,
  ⟨highNodesPart07, Row0046Part07.lo⟩,
  ⟨highNodesPart08, Row0046Part08.lo⟩,
  ⟨highNodesPart09, Row0046Part09.lo⟩,
  ⟨highNodesPart10, Row0046Part10.lo⟩,
  ⟨highNodesPart11, Row0046Part11.lo⟩,
  ⟨highNodesPart12, Row0046Part12.lo⟩,
  ⟨highNodesPart13, Row0046Part13.lo⟩,
  ⟨highNodesPart14, Row0046Part14.lo⟩,
  ⟨highNodesPart15, Row0046Part15.lo⟩,
  ⟨highNodesPart16, Row0046Part16.lo⟩,
  ⟨highNodesPart17, Row0046Part17.lo⟩,
  ⟨highNodesPart18, Row0046Part18.lo⟩,
  ⟨highNodesPart19, Row0046Part19.lo⟩,
  ⟨highNodesPart20, Row0046Part20.lo⟩,
  ⟨highNodesPart21, Row0046Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x5c3ccccb4c34372b4100b5344e386d9febbb7613bd44774d4abbf066175107b133e04bc2d1f16d8b21cc92ee025eb4f041016226af87e225b51a3ea7b045e45123da884c3878dbe2d2e690f6c08be5d18a16d0d53111b9e64ba33f4e3379716d2b80b82188343f710e9af3f3b4b9c94f57c626257f9ab35457bf70d4fa2a50a05f7159a73a1a5caf176acbc6727f55de7bd1671b290e6e05bea4d9c04affa7c6c68d8dc4253840ca63e046d010c4a8cac06090cbb28bcc7f8948ebf7c879ed225e3ee7ae10e8f38be793a2fa95ef4b3256120101a245fbe525069cf5e790219a4d25c890c38d811afac64a66cd8b398a4ee714ab0ccc3103e05da83d76d59ae8c4b3ce58fc21174e238f59153d644770084456053b41ffd923e30112444d1481786cf370cd537f9f6bed5e7930796bcc7ea2a819d523151c9455437b148c50589642c1e5da6882adebb14acddb48251494ce87ac71669cac635e6c86168515ce15a42a3d613cb946991a6b9dde2f43df97a4417f4a077bc5f42415a80599b45327a1c934cd075eb98a6966e3660d267db6231a5cc5d3c38565664d8237a781c1fde758d979747b873c0c034de5930456f4 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0046Part00.lo_sum,
    Row0046Part01.lo_sum,
    Row0046Part02.lo_sum,
    Row0046Part03.lo_sum,
    Row0046Part04.lo_sum,
    Row0046Part05.lo_sum,
    Row0046Part06.lo_sum,
    Row0046Part07.lo_sum,
    Row0046Part08.lo_sum,
    Row0046Part09.lo_sum,
    Row0046Part10.lo_sum,
    Row0046Part11.lo_sum,
    Row0046Part12.lo_sum,
    Row0046Part13.lo_sum,
    Row0046Part14.lo_sum,
    Row0046Part15.lo_sum,
    Row0046Part16.lo_sum,
    Row0046Part17.lo_sum,
    Row0046Part18.lo_sum,
    Row0046Part19.lo_sum,
    Row0046Part20.lo_sum,
    Row0046Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0046Part00.hi⟩,
  ⟨highNodesPart01, Row0046Part01.hi⟩,
  ⟨highNodesPart02, Row0046Part02.hi⟩,
  ⟨highNodesPart03, Row0046Part03.hi⟩,
  ⟨highNodesPart04, Row0046Part04.hi⟩,
  ⟨highNodesPart05, Row0046Part05.hi⟩,
  ⟨highNodesPart06, Row0046Part06.hi⟩,
  ⟨highNodesPart07, Row0046Part07.hi⟩,
  ⟨highNodesPart08, Row0046Part08.hi⟩,
  ⟨highNodesPart09, Row0046Part09.hi⟩,
  ⟨highNodesPart10, Row0046Part10.hi⟩,
  ⟨highNodesPart11, Row0046Part11.hi⟩,
  ⟨highNodesPart12, Row0046Part12.hi⟩,
  ⟨highNodesPart13, Row0046Part13.hi⟩,
  ⟨highNodesPart14, Row0046Part14.hi⟩,
  ⟨highNodesPart15, Row0046Part15.hi⟩,
  ⟨highNodesPart16, Row0046Part16.hi⟩,
  ⟨highNodesPart17, Row0046Part17.hi⟩,
  ⟨highNodesPart18, Row0046Part18.hi⟩,
  ⟨highNodesPart19, Row0046Part19.hi⟩,
  ⟨highNodesPart20, Row0046Part20.hi⟩,
  ⟨highNodesPart21, Row0046Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x5c3ccccb4c34372b4100b5344e386d9febbb7613bd44774d4abbf066175107b133e04bc2d1f16d8b21cc92ee025eb4f041016226af87e225b51a3ea7b045e45123da884c3878dbe2d2e690f6c08be5d18a16d0d53111b9e64ba33f4e3379716d2b80b82188343f710e9af3f3b4b9c94f57c626257f9ab35457bf70d4fa2a50a05f7159a73a1a5caf176acbc6727f55de7bd1671b290e6e05bea4d9c04affa7c6c68d8dc4253840ca63e046d010c4a8cac06090cbb28bcc7f8948ebf7c879ed225e3ee7ae10e8f38be793a2fa95ef4b3256120101a245fbe525069cf5e790219a4d25c890c38d811afac64a66cd8b398a4ee714ab0ccc3103e05da83d76d59ae8c4b3ce58fc21174e238f59153d644770084456053b41ffd923e30112444d1481786cf370cd537f9f6bed5e7930796bcc7ea2a819d523151c9455437b148c50589642c1e5da6882adebb14acddb48251494ce87ac71669cac635e6c86168515ce15a42a3d613cb946991a6b9dde2f43df97a4417f4a077bc5f42415a80599b45327a1c934cd075eb98a6966e3660d267db6231a5cc5d3c38565664d8237a781c1fde758d979747b873c0c034de5930456f9 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0046Part00.hi_sum,
    Row0046Part01.hi_sum,
    Row0046Part02.hi_sum,
    Row0046Part03.hi_sum,
    Row0046Part04.hi_sum,
    Row0046Part05.hi_sum,
    Row0046Part06.hi_sum,
    Row0046Part07.hi_sum,
    Row0046Part08.hi_sum,
    Row0046Part09.hi_sum,
    Row0046Part10.hi_sum,
    Row0046Part11.hi_sum,
    Row0046Part12.hi_sum,
    Row0046Part13.hi_sum,
    Row0046Part14.hi_sum,
    Row0046Part15.hi_sum,
    Row0046Part16.hi_sum,
    Row0046Part17.hi_sum,
    Row0046Part18.hi_sum,
    Row0046Part19.hi_sum,
    Row0046Part20.hi_sum,
    Row0046Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (45 : Fin 1000) = true := by
  have hlo : (rowAt (45 : Fin 1000).val).lo = 0x5c3ccccb4c34372b4100b5344e386d9febbb7613bd44774d4abbf066175107b133e04bc2d1f16d8b21cc92ee025eb4f041016226af87e225b51a3ea7b045e45123da884c3878dbe2d2e690f6c08be5d18a16d0d53111b9e64ba33f4e3379716d2b80b82188343f710e9af3f3b4b9c94f57c626257f9ab35457bf70d4fa2a50a05f7159a73a1a5caf176acbc6727f55de7bd1671b290e6e05bea4d9c04affa7c6c68d8dc4253840ca63e046d010c4a8cac06090cbb28bcc7f8948ebf7c879ed225e3ee7ae10e8f38be793a2fa95ef4b3256120101a245fbe525069cf5e790219a4d25c890c38d811afac64a66cd8b398a4ee714ab0ccc3103e05da83d76d59ae8c4b3ce58fc21174e238f59153d644770084456053b41ffd923e30112444d1481786cf370cd537f9f6bed5e7930796bcc7ea2a819d523151c9455437b148c50589642c1e5da6882adebb14acddb48251494ce87ac71669cac635e6c86168515ce15a42a3d613cb946991a6b9dde2f43df97a4417f4a077bc5f42415a80599b45327a1c934cd075eb98a6966e3660d267db6231a5cc5d3c38565664d8237a781c1fde758d979747b873c0c034de5930456f4 := by decide +kernel
  have hden : bracketDen (focusAt (45 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x5c3ccccb4c34372b4100b5344e386d9febbb7613bd44774d4abbf066175107b133e04bc2d1f16d8b21cc92ee025eb4f041016226af87e225b51a3ea7b045e45123da884c3878dbe2d2e690f6c08be5d18a16d0d53111b9e64ba33f4e3379716d2b80b82188343f710e9af3f3b4b9c94f57c626257f9ab35457bf70d4fa2a50a05f7159a73a1a5caf176acbc6727f55de7bd1671b290e6e05bea4d9c04affa7c6c68d8dc4253840ca63e046d010c4a8cac06090cbb28bcc7f8948ebf7c879ed225e3ee7ae10e8f38be793a2fa95ef4b3256120101a245fbe525069cf5e790219a4d25c890c38d811afac64a66cd8b398a4ee714ab0ccc3103e05da83d76d59ae8c4b3ce58fc21174e238f59153d644770084456053b41ffd923e30112444d1481786cf370cd537f9f6bed5e7930796bcc7ea2a819d523151c9455437b148c50589642c1e5da6882adebb14acddb48251494ce87ac71669cac635e6c86168515ce15a42a3d613cb946991a6b9dde2f43df97a4417f4a077bc5f42415a80599b45327a1c934cd075eb98a6966e3660d267db6231a5cc5d3c38565664d8237a781c1fde758d979747b873c0c034de5930456f4 : ℤ) + 5 = 0x5c3ccccb4c34372b4100b5344e386d9febbb7613bd44774d4abbf066175107b133e04bc2d1f16d8b21cc92ee025eb4f041016226af87e225b51a3ea7b045e45123da884c3878dbe2d2e690f6c08be5d18a16d0d53111b9e64ba33f4e3379716d2b80b82188343f710e9af3f3b4b9c94f57c626257f9ab35457bf70d4fa2a50a05f7159a73a1a5caf176acbc6727f55de7bd1671b290e6e05bea4d9c04affa7c6c68d8dc4253840ca63e046d010c4a8cac06090cbb28bcc7f8948ebf7c879ed225e3ee7ae10e8f38be793a2fa95ef4b3256120101a245fbe525069cf5e790219a4d25c890c38d811afac64a66cd8b398a4ee714ab0ccc3103e05da83d76d59ae8c4b3ce58fc21174e238f59153d644770084456053b41ffd923e30112444d1481786cf370cd537f9f6bed5e7930796bcc7ea2a819d523151c9455437b148c50589642c1e5da6882adebb14acddb48251494ce87ac71669cac635e6c86168515ce15a42a3d613cb946991a6b9dde2f43df97a4417f4a077bc5f42415a80599b45327a1c934cd075eb98a6966e3660d267db6231a5cc5d3c38565664d8237a781c1fde758d979747b873c0c034de5930456f9 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0046 :
    betaHardy (catalogLo (45 : Fin 1000)) * betaHardy (catalogHi (45 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
