import Fujii.HardyHigh.Row0091Part00
import Fujii.HardyHigh.Row0091Part01
import Fujii.HardyHigh.Row0091Part02
import Fujii.HardyHigh.Row0091Part03
import Fujii.HardyHigh.Row0091Part04
import Fujii.HardyHigh.Row0091Part05
import Fujii.HardyHigh.Row0091Part06
import Fujii.HardyHigh.Row0091Part07
import Fujii.HardyHigh.Row0091Part08
import Fujii.HardyHigh.Row0091Part09
import Fujii.HardyHigh.Row0091Part10
import Fujii.HardyHigh.Row0091Part11
import Fujii.HardyHigh.Row0091Part12
import Fujii.HardyHigh.Row0091Part13
import Fujii.HardyHigh.Row0091Part14
import Fujii.HardyHigh.Row0091Part15
import Fujii.HardyHigh.Row0091Part16
import Fujii.HardyHigh.Row0091Part17
import Fujii.HardyHigh.Row0091Part18
import Fujii.HardyHigh.Row0091Part19
import Fujii.HardyHigh.Row0091Part20
import Fujii.HardyHigh.Row0091Part21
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
  ⟨highNodesPart00, Row0091Part00.lo⟩,
  ⟨highNodesPart01, Row0091Part01.lo⟩,
  ⟨highNodesPart02, Row0091Part02.lo⟩,
  ⟨highNodesPart03, Row0091Part03.lo⟩,
  ⟨highNodesPart04, Row0091Part04.lo⟩,
  ⟨highNodesPart05, Row0091Part05.lo⟩,
  ⟨highNodesPart06, Row0091Part06.lo⟩,
  ⟨highNodesPart07, Row0091Part07.lo⟩,
  ⟨highNodesPart08, Row0091Part08.lo⟩,
  ⟨highNodesPart09, Row0091Part09.lo⟩,
  ⟨highNodesPart10, Row0091Part10.lo⟩,
  ⟨highNodesPart11, Row0091Part11.lo⟩,
  ⟨highNodesPart12, Row0091Part12.lo⟩,
  ⟨highNodesPart13, Row0091Part13.lo⟩,
  ⟨highNodesPart14, Row0091Part14.lo⟩,
  ⟨highNodesPart15, Row0091Part15.lo⟩,
  ⟨highNodesPart16, Row0091Part16.lo⟩,
  ⟨highNodesPart17, Row0091Part17.lo⟩,
  ⟨highNodesPart18, Row0091Part18.lo⟩,
  ⟨highNodesPart19, Row0091Part19.lo⟩,
  ⟨highNodesPart20, Row0091Part20.lo⟩,
  ⟨highNodesPart21, Row0091Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x9dbf90efc8ddc5040db776711661d8655760c5eef075fb61ff443ac1be35bd8bc31e35993402c9e1f9060b8d693a22ccab52941c2f29afff04986ca4b713655110c0acec3635a69449edef4dfb220899a1a5b21b8b98be4df81904311e17d97f33c429fbc593b2634e3d4437e70b11437bd8607d22a01b4ee32b4d8b9618653fe2d9f8ed503ae5865dec1699bcff98b09034f69349fe1d8bcb92e8672e23b7f73c2257c594c322079c5fb92274dfa14eaee418c94e8870699b0b0bf224bafd11bbb8b246e39381ca7a1614220f115783ad68451620cb71325c6e9200b8adad1c6e2c5abc2a13a4cc3c1f35dc279e8c59d0174d985a976a7184fe18d72f33005f6d738e29c80a2360979ccf8686bf3e0c0fbdb4bf4ebf2c031aa6fb486709b4554630da9e288082b55de0a37c28bbb0e7636a871c92a476f21c759dd5dbeb1fc6bdc834d6407dc759fca51918426e1d778401f5936314790fd0e31493a0ee5853d3390151d9de3bc6294044510c6881de5c8a56cd99f835e1cb2d3a57a7afd98497aca98485bdf423e10cbc7a0f517b8e4f387d08cba7799b040a870be687e41157eddaecbf57a4203f2e24044ec210ce81 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0091Part00.lo_sum,
    Row0091Part01.lo_sum,
    Row0091Part02.lo_sum,
    Row0091Part03.lo_sum,
    Row0091Part04.lo_sum,
    Row0091Part05.lo_sum,
    Row0091Part06.lo_sum,
    Row0091Part07.lo_sum,
    Row0091Part08.lo_sum,
    Row0091Part09.lo_sum,
    Row0091Part10.lo_sum,
    Row0091Part11.lo_sum,
    Row0091Part12.lo_sum,
    Row0091Part13.lo_sum,
    Row0091Part14.lo_sum,
    Row0091Part15.lo_sum,
    Row0091Part16.lo_sum,
    Row0091Part17.lo_sum,
    Row0091Part18.lo_sum,
    Row0091Part19.lo_sum,
    Row0091Part20.lo_sum,
    Row0091Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0091Part00.hi⟩,
  ⟨highNodesPart01, Row0091Part01.hi⟩,
  ⟨highNodesPart02, Row0091Part02.hi⟩,
  ⟨highNodesPart03, Row0091Part03.hi⟩,
  ⟨highNodesPart04, Row0091Part04.hi⟩,
  ⟨highNodesPart05, Row0091Part05.hi⟩,
  ⟨highNodesPart06, Row0091Part06.hi⟩,
  ⟨highNodesPart07, Row0091Part07.hi⟩,
  ⟨highNodesPart08, Row0091Part08.hi⟩,
  ⟨highNodesPart09, Row0091Part09.hi⟩,
  ⟨highNodesPart10, Row0091Part10.hi⟩,
  ⟨highNodesPart11, Row0091Part11.hi⟩,
  ⟨highNodesPart12, Row0091Part12.hi⟩,
  ⟨highNodesPart13, Row0091Part13.hi⟩,
  ⟨highNodesPart14, Row0091Part14.hi⟩,
  ⟨highNodesPart15, Row0091Part15.hi⟩,
  ⟨highNodesPart16, Row0091Part16.hi⟩,
  ⟨highNodesPart17, Row0091Part17.hi⟩,
  ⟨highNodesPart18, Row0091Part18.hi⟩,
  ⟨highNodesPart19, Row0091Part19.hi⟩,
  ⟨highNodesPart20, Row0091Part20.hi⟩,
  ⟨highNodesPart21, Row0091Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x9dbf90efc8ddc5040db776711661d8655760c5eef075fb61ff443ac1be35bd8bc31e35993402c9e1f9060b8d693a22ccab52941c2f29afff04986ca4b713655110c0acec3635a69449edef4dfb220899a1a5b21b8b98be4df81904311e17d97f33c429fbc593b2634e3d4437e70b11437bd8607d22a01b4ee32b4d8b9618653fe2d9f8ed503ae5865dec1699bcff98b09034f69349fe1d8bcb92e8672e23b7f73c2257c594c322079c5fb92274dfa14eaee418c94e8870699b0b0bf224bafd11bbb8b246e39381ca7a1614220f115783ad68451620cb71325c6e9200b8adad1c6e2c5abc2a13a4cc3c1f35dc279e8c59d0174d985a976a7184fe18d72f33005f6d738e29c80a2360979ccf8686bf3e0c0fbdb4bf4ebf2c031aa6fb486709b4554630da9e288082b55de0a37c28bbb0e7636a871c92a476f21c759dd5dbeb1fc6bdc834d6407dc759fca51918426e1d778401f5936314790fd0e31493a0ee5853d3390151d9de3bc6294044510c6881de5c8a56cd99f835e1cb2d3a57a7afd98497aca98485bdf423e10cbc7a0f517b8e4f387d08cba7799b040a870be687e41157eddaecbf57a4203f2e24044ec210ce86 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0091Part00.hi_sum,
    Row0091Part01.hi_sum,
    Row0091Part02.hi_sum,
    Row0091Part03.hi_sum,
    Row0091Part04.hi_sum,
    Row0091Part05.hi_sum,
    Row0091Part06.hi_sum,
    Row0091Part07.hi_sum,
    Row0091Part08.hi_sum,
    Row0091Part09.hi_sum,
    Row0091Part10.hi_sum,
    Row0091Part11.hi_sum,
    Row0091Part12.hi_sum,
    Row0091Part13.hi_sum,
    Row0091Part14.hi_sum,
    Row0091Part15.hi_sum,
    Row0091Part16.hi_sum,
    Row0091Part17.hi_sum,
    Row0091Part18.hi_sum,
    Row0091Part19.hi_sum,
    Row0091Part20.hi_sum,
    Row0091Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (90 : Fin 1000) = true := by
  have hlo : (rowAt (90 : Fin 1000).val).lo = 0x9dbf90efc8ddc5040db776711661d8655760c5eef075fb61ff443ac1be35bd8bc31e35993402c9e1f9060b8d693a22ccab52941c2f29afff04986ca4b713655110c0acec3635a69449edef4dfb220899a1a5b21b8b98be4df81904311e17d97f33c429fbc593b2634e3d4437e70b11437bd8607d22a01b4ee32b4d8b9618653fe2d9f8ed503ae5865dec1699bcff98b09034f69349fe1d8bcb92e8672e23b7f73c2257c594c322079c5fb92274dfa14eaee418c94e8870699b0b0bf224bafd11bbb8b246e39381ca7a1614220f115783ad68451620cb71325c6e9200b8adad1c6e2c5abc2a13a4cc3c1f35dc279e8c59d0174d985a976a7184fe18d72f33005f6d738e29c80a2360979ccf8686bf3e0c0fbdb4bf4ebf2c031aa6fb486709b4554630da9e288082b55de0a37c28bbb0e7636a871c92a476f21c759dd5dbeb1fc6bdc834d6407dc759fca51918426e1d778401f5936314790fd0e31493a0ee5853d3390151d9de3bc6294044510c6881de5c8a56cd99f835e1cb2d3a57a7afd98497aca98485bdf423e10cbc7a0f517b8e4f387d08cba7799b040a870be687e41157eddaecbf57a4203f2e24044ec210ce81 := by decide +kernel
  have hden : bracketDen (focusAt (90 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x9dbf90efc8ddc5040db776711661d8655760c5eef075fb61ff443ac1be35bd8bc31e35993402c9e1f9060b8d693a22ccab52941c2f29afff04986ca4b713655110c0acec3635a69449edef4dfb220899a1a5b21b8b98be4df81904311e17d97f33c429fbc593b2634e3d4437e70b11437bd8607d22a01b4ee32b4d8b9618653fe2d9f8ed503ae5865dec1699bcff98b09034f69349fe1d8bcb92e8672e23b7f73c2257c594c322079c5fb92274dfa14eaee418c94e8870699b0b0bf224bafd11bbb8b246e39381ca7a1614220f115783ad68451620cb71325c6e9200b8adad1c6e2c5abc2a13a4cc3c1f35dc279e8c59d0174d985a976a7184fe18d72f33005f6d738e29c80a2360979ccf8686bf3e0c0fbdb4bf4ebf2c031aa6fb486709b4554630da9e288082b55de0a37c28bbb0e7636a871c92a476f21c759dd5dbeb1fc6bdc834d6407dc759fca51918426e1d778401f5936314790fd0e31493a0ee5853d3390151d9de3bc6294044510c6881de5c8a56cd99f835e1cb2d3a57a7afd98497aca98485bdf423e10cbc7a0f517b8e4f387d08cba7799b040a870be687e41157eddaecbf57a4203f2e24044ec210ce81 : ℤ) + 5 = 0x9dbf90efc8ddc5040db776711661d8655760c5eef075fb61ff443ac1be35bd8bc31e35993402c9e1f9060b8d693a22ccab52941c2f29afff04986ca4b713655110c0acec3635a69449edef4dfb220899a1a5b21b8b98be4df81904311e17d97f33c429fbc593b2634e3d4437e70b11437bd8607d22a01b4ee32b4d8b9618653fe2d9f8ed503ae5865dec1699bcff98b09034f69349fe1d8bcb92e8672e23b7f73c2257c594c322079c5fb92274dfa14eaee418c94e8870699b0b0bf224bafd11bbb8b246e39381ca7a1614220f115783ad68451620cb71325c6e9200b8adad1c6e2c5abc2a13a4cc3c1f35dc279e8c59d0174d985a976a7184fe18d72f33005f6d738e29c80a2360979ccf8686bf3e0c0fbdb4bf4ebf2c031aa6fb486709b4554630da9e288082b55de0a37c28bbb0e7636a871c92a476f21c759dd5dbeb1fc6bdc834d6407dc759fca51918426e1d778401f5936314790fd0e31493a0ee5853d3390151d9de3bc6294044510c6881de5c8a56cd99f835e1cb2d3a57a7afd98497aca98485bdf423e10cbc7a0f517b8e4f387d08cba7799b040a870be687e41157eddaecbf57a4203f2e24044ec210ce86 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0091 :
    betaHardy (catalogLo (90 : Fin 1000)) * betaHardy (catalogHi (90 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
