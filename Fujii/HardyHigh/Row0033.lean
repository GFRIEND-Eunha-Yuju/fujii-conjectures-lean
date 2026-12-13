import Fujii.HardyHigh.Row0033Part00
import Fujii.HardyHigh.Row0033Part01
import Fujii.HardyHigh.Row0033Part02
import Fujii.HardyHigh.Row0033Part03
import Fujii.HardyHigh.Row0033Part04
import Fujii.HardyHigh.Row0033Part05
import Fujii.HardyHigh.Row0033Part06
import Fujii.HardyHigh.Row0033Part07
import Fujii.HardyHigh.Row0033Part08
import Fujii.HardyHigh.Row0033Part09
import Fujii.HardyHigh.Row0033Part10
import Fujii.HardyHigh.Row0033Part11
import Fujii.HardyHigh.Row0033Part12
import Fujii.HardyHigh.Row0033Part13
import Fujii.HardyHigh.Row0033Part14
import Fujii.HardyHigh.Row0033Part15
import Fujii.HardyHigh.Row0033Part16
import Fujii.HardyHigh.Row0033Part17
import Fujii.HardyHigh.Row0033Part18
import Fujii.HardyHigh.Row0033Part19
import Fujii.HardyHigh.Row0033Part20
import Fujii.HardyHigh.Row0033Part21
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
  ⟨highNodesPart00, Row0033Part00.lo⟩,
  ⟨highNodesPart01, Row0033Part01.lo⟩,
  ⟨highNodesPart02, Row0033Part02.lo⟩,
  ⟨highNodesPart03, Row0033Part03.lo⟩,
  ⟨highNodesPart04, Row0033Part04.lo⟩,
  ⟨highNodesPart05, Row0033Part05.lo⟩,
  ⟨highNodesPart06, Row0033Part06.lo⟩,
  ⟨highNodesPart07, Row0033Part07.lo⟩,
  ⟨highNodesPart08, Row0033Part08.lo⟩,
  ⟨highNodesPart09, Row0033Part09.lo⟩,
  ⟨highNodesPart10, Row0033Part10.lo⟩,
  ⟨highNodesPart11, Row0033Part11.lo⟩,
  ⟨highNodesPart12, Row0033Part12.lo⟩,
  ⟨highNodesPart13, Row0033Part13.lo⟩,
  ⟨highNodesPart14, Row0033Part14.lo⟩,
  ⟨highNodesPart15, Row0033Part15.lo⟩,
  ⟨highNodesPart16, Row0033Part16.lo⟩,
  ⟨highNodesPart17, Row0033Part17.lo⟩,
  ⟨highNodesPart18, Row0033Part18.lo⟩,
  ⟨highNodesPart19, Row0033Part19.lo⟩,
  ⟨highNodesPart20, Row0033Part20.lo⟩,
  ⟨highNodesPart21, Row0033Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x4827cddcfffd54f5ae89a289e3823f9e2beb8c63b5d450397aca420c2e73e983872887521179bab5984469323d287745237562113c061ee19804e9c17e977be07b7af9c039296a37cb60ee0f32bd67c584e2852227d3cfc799cabbaaf92a63ea26d574d5c1bb9e1a79110f1c6f73b9f78aa55a967d6df5d01d8db77ac58ee6ca454799cb1598b4772cde6b27d7a968fdf59a974fc8ccbe72135a7765470cb274d74f95a084274e4729ff158dbc659a459976e84d3b4d1cf98f826666852bb9330741f67f52a1e2df38df1cc58515516bf6a644bb942c136d0a014ff443d83d55ec2f47ca4baa845682f83e5e4b9f9d800aeab70e6b4c784620c43b3b022bbaa5dbb43357df60070d6b4c836329fab25ed0ff3fb4a2cf21b24248777a6abce7b53622e25663b85cc09d38a27407dd98403cb9ac59280d2bf752c3c6b7f2f9005e13143a285f78b220d3a764796d86bce0a91e99dd5d0fe4002aff0a45cc6c307140fc9c12a44ba6d5c7aad6817501ca0bbc9c6a0b9f63c36a2715749102b05a655d65dc64e7ad6a2a88d01261faf505d5c6bbf595421b112c8ad5b00b8f01a8cb250ad7287be1d598104de2efcc19b7dd59 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0033Part00.lo_sum,
    Row0033Part01.lo_sum,
    Row0033Part02.lo_sum,
    Row0033Part03.lo_sum,
    Row0033Part04.lo_sum,
    Row0033Part05.lo_sum,
    Row0033Part06.lo_sum,
    Row0033Part07.lo_sum,
    Row0033Part08.lo_sum,
    Row0033Part09.lo_sum,
    Row0033Part10.lo_sum,
    Row0033Part11.lo_sum,
    Row0033Part12.lo_sum,
    Row0033Part13.lo_sum,
    Row0033Part14.lo_sum,
    Row0033Part15.lo_sum,
    Row0033Part16.lo_sum,
    Row0033Part17.lo_sum,
    Row0033Part18.lo_sum,
    Row0033Part19.lo_sum,
    Row0033Part20.lo_sum,
    Row0033Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0033Part00.hi⟩,
  ⟨highNodesPart01, Row0033Part01.hi⟩,
  ⟨highNodesPart02, Row0033Part02.hi⟩,
  ⟨highNodesPart03, Row0033Part03.hi⟩,
  ⟨highNodesPart04, Row0033Part04.hi⟩,
  ⟨highNodesPart05, Row0033Part05.hi⟩,
  ⟨highNodesPart06, Row0033Part06.hi⟩,
  ⟨highNodesPart07, Row0033Part07.hi⟩,
  ⟨highNodesPart08, Row0033Part08.hi⟩,
  ⟨highNodesPart09, Row0033Part09.hi⟩,
  ⟨highNodesPart10, Row0033Part10.hi⟩,
  ⟨highNodesPart11, Row0033Part11.hi⟩,
  ⟨highNodesPart12, Row0033Part12.hi⟩,
  ⟨highNodesPart13, Row0033Part13.hi⟩,
  ⟨highNodesPart14, Row0033Part14.hi⟩,
  ⟨highNodesPart15, Row0033Part15.hi⟩,
  ⟨highNodesPart16, Row0033Part16.hi⟩,
  ⟨highNodesPart17, Row0033Part17.hi⟩,
  ⟨highNodesPart18, Row0033Part18.hi⟩,
  ⟨highNodesPart19, Row0033Part19.hi⟩,
  ⟨highNodesPart20, Row0033Part20.hi⟩,
  ⟨highNodesPart21, Row0033Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x4827cddcfffd54f5ae89a289e3823f9e2beb8c63b5d450397aca420c2e73e983872887521179bab5984469323d287745237562113c061ee19804e9c17e977be07b7af9c039296a37cb60ee0f32bd67c584e2852227d3cfc799cabbaaf92a63ea26d574d5c1bb9e1a79110f1c6f73b9f78aa55a967d6df5d01d8db77ac58ee6ca454799cb1598b4772cde6b27d7a968fdf59a974fc8ccbe72135a7765470cb274d74f95a084274e4729ff158dbc659a459976e84d3b4d1cf98f826666852bb9330741f67f52a1e2df38df1cc58515516bf6a644bb942c136d0a014ff443d83d55ec2f47ca4baa845682f83e5e4b9f9d800aeab70e6b4c784620c43b3b022bbaa5dbb43357df60070d6b4c836329fab25ed0ff3fb4a2cf21b24248777a6abce7b53622e25663b85cc09d38a27407dd98403cb9ac59280d2bf752c3c6b7f2f9005e13143a285f78b220d3a764796d86bce0a91e99dd5d0fe4002aff0a45cc6c307140fc9c12a44ba6d5c7aad6817501ca0bbc9c6a0b9f63c36a2715749102b05a655d65dc64e7ad6a2a88d01261faf505d5c6bbf595421b112c8ad5b00b8f01a8cb250ad7287be1d598104de2efcc19b7dd5e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0033Part00.hi_sum,
    Row0033Part01.hi_sum,
    Row0033Part02.hi_sum,
    Row0033Part03.hi_sum,
    Row0033Part04.hi_sum,
    Row0033Part05.hi_sum,
    Row0033Part06.hi_sum,
    Row0033Part07.hi_sum,
    Row0033Part08.hi_sum,
    Row0033Part09.hi_sum,
    Row0033Part10.hi_sum,
    Row0033Part11.hi_sum,
    Row0033Part12.hi_sum,
    Row0033Part13.hi_sum,
    Row0033Part14.hi_sum,
    Row0033Part15.hi_sum,
    Row0033Part16.hi_sum,
    Row0033Part17.hi_sum,
    Row0033Part18.hi_sum,
    Row0033Part19.hi_sum,
    Row0033Part20.hi_sum,
    Row0033Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (32 : Fin 1000) = true := by
  have hlo : (rowAt (32 : Fin 1000).val).lo = 0x4827cddcfffd54f5ae89a289e3823f9e2beb8c63b5d450397aca420c2e73e983872887521179bab5984469323d287745237562113c061ee19804e9c17e977be07b7af9c039296a37cb60ee0f32bd67c584e2852227d3cfc799cabbaaf92a63ea26d574d5c1bb9e1a79110f1c6f73b9f78aa55a967d6df5d01d8db77ac58ee6ca454799cb1598b4772cde6b27d7a968fdf59a974fc8ccbe72135a7765470cb274d74f95a084274e4729ff158dbc659a459976e84d3b4d1cf98f826666852bb9330741f67f52a1e2df38df1cc58515516bf6a644bb942c136d0a014ff443d83d55ec2f47ca4baa845682f83e5e4b9f9d800aeab70e6b4c784620c43b3b022bbaa5dbb43357df60070d6b4c836329fab25ed0ff3fb4a2cf21b24248777a6abce7b53622e25663b85cc09d38a27407dd98403cb9ac59280d2bf752c3c6b7f2f9005e13143a285f78b220d3a764796d86bce0a91e99dd5d0fe4002aff0a45cc6c307140fc9c12a44ba6d5c7aad6817501ca0bbc9c6a0b9f63c36a2715749102b05a655d65dc64e7ad6a2a88d01261faf505d5c6bbf595421b112c8ad5b00b8f01a8cb250ad7287be1d598104de2efcc19b7dd59 := by decide +kernel
  have hden : bracketDen (focusAt (32 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x4827cddcfffd54f5ae89a289e3823f9e2beb8c63b5d450397aca420c2e73e983872887521179bab5984469323d287745237562113c061ee19804e9c17e977be07b7af9c039296a37cb60ee0f32bd67c584e2852227d3cfc799cabbaaf92a63ea26d574d5c1bb9e1a79110f1c6f73b9f78aa55a967d6df5d01d8db77ac58ee6ca454799cb1598b4772cde6b27d7a968fdf59a974fc8ccbe72135a7765470cb274d74f95a084274e4729ff158dbc659a459976e84d3b4d1cf98f826666852bb9330741f67f52a1e2df38df1cc58515516bf6a644bb942c136d0a014ff443d83d55ec2f47ca4baa845682f83e5e4b9f9d800aeab70e6b4c784620c43b3b022bbaa5dbb43357df60070d6b4c836329fab25ed0ff3fb4a2cf21b24248777a6abce7b53622e25663b85cc09d38a27407dd98403cb9ac59280d2bf752c3c6b7f2f9005e13143a285f78b220d3a764796d86bce0a91e99dd5d0fe4002aff0a45cc6c307140fc9c12a44ba6d5c7aad6817501ca0bbc9c6a0b9f63c36a2715749102b05a655d65dc64e7ad6a2a88d01261faf505d5c6bbf595421b112c8ad5b00b8f01a8cb250ad7287be1d598104de2efcc19b7dd59 : ℤ) + 5 = 0x4827cddcfffd54f5ae89a289e3823f9e2beb8c63b5d450397aca420c2e73e983872887521179bab5984469323d287745237562113c061ee19804e9c17e977be07b7af9c039296a37cb60ee0f32bd67c584e2852227d3cfc799cabbaaf92a63ea26d574d5c1bb9e1a79110f1c6f73b9f78aa55a967d6df5d01d8db77ac58ee6ca454799cb1598b4772cde6b27d7a968fdf59a974fc8ccbe72135a7765470cb274d74f95a084274e4729ff158dbc659a459976e84d3b4d1cf98f826666852bb9330741f67f52a1e2df38df1cc58515516bf6a644bb942c136d0a014ff443d83d55ec2f47ca4baa845682f83e5e4b9f9d800aeab70e6b4c784620c43b3b022bbaa5dbb43357df60070d6b4c836329fab25ed0ff3fb4a2cf21b24248777a6abce7b53622e25663b85cc09d38a27407dd98403cb9ac59280d2bf752c3c6b7f2f9005e13143a285f78b220d3a764796d86bce0a91e99dd5d0fe4002aff0a45cc6c307140fc9c12a44ba6d5c7aad6817501ca0bbc9c6a0b9f63c36a2715749102b05a655d65dc64e7ad6a2a88d01261faf505d5c6bbf595421b112c8ad5b00b8f01a8cb250ad7287be1d598104de2efcc19b7dd5e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0033 :
    betaHardy (catalogLo (32 : Fin 1000)) * betaHardy (catalogHi (32 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
