import Fujii.HardyHigh.Row0120Part00
import Fujii.HardyHigh.Row0120Part01
import Fujii.HardyHigh.Row0120Part02
import Fujii.HardyHigh.Row0120Part03
import Fujii.HardyHigh.Row0120Part04
import Fujii.HardyHigh.Row0120Part05
import Fujii.HardyHigh.Row0120Part06
import Fujii.HardyHigh.Row0120Part07
import Fujii.HardyHigh.Row0120Part08
import Fujii.HardyHigh.Row0120Part09
import Fujii.HardyHigh.Row0120Part10
import Fujii.HardyHigh.Row0120Part11
import Fujii.HardyHigh.Row0120Part12
import Fujii.HardyHigh.Row0120Part13
import Fujii.HardyHigh.Row0120Part14
import Fujii.HardyHigh.Row0120Part15
import Fujii.HardyHigh.Row0120Part16
import Fujii.HardyHigh.Row0120Part17
import Fujii.HardyHigh.Row0120Part18
import Fujii.HardyHigh.Row0120Part19
import Fujii.HardyHigh.Row0120Part20
import Fujii.HardyHigh.Row0120Part21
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
  ⟨highNodesPart00, Row0120Part00.lo⟩,
  ⟨highNodesPart01, Row0120Part01.lo⟩,
  ⟨highNodesPart02, Row0120Part02.lo⟩,
  ⟨highNodesPart03, Row0120Part03.lo⟩,
  ⟨highNodesPart04, Row0120Part04.lo⟩,
  ⟨highNodesPart05, Row0120Part05.lo⟩,
  ⟨highNodesPart06, Row0120Part06.lo⟩,
  ⟨highNodesPart07, Row0120Part07.lo⟩,
  ⟨highNodesPart08, Row0120Part08.lo⟩,
  ⟨highNodesPart09, Row0120Part09.lo⟩,
  ⟨highNodesPart10, Row0120Part10.lo⟩,
  ⟨highNodesPart11, Row0120Part11.lo⟩,
  ⟨highNodesPart12, Row0120Part12.lo⟩,
  ⟨highNodesPart13, Row0120Part13.lo⟩,
  ⟨highNodesPart14, Row0120Part14.lo⟩,
  ⟨highNodesPart15, Row0120Part15.lo⟩,
  ⟨highNodesPart16, Row0120Part16.lo⟩,
  ⟨highNodesPart17, Row0120Part17.lo⟩,
  ⟨highNodesPart18, Row0120Part18.lo⟩,
  ⟨highNodesPart19, Row0120Part19.lo⟩,
  ⟨highNodesPart20, Row0120Part20.lo⟩,
  ⟨highNodesPart21, Row0120Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc421cb1f61c18df801085814973442f757721246f99264aad3467c7c682b261d37b185e827aa623b49e27c3c9471a17c5eb96445e04693bd90b86481705be79572027dc064154b5140c939d5127ec40260906143ad4816e5a1d8533a33b2faa45edb94d3caf6bf84e34fb9f798892d6657cea6e6980071588169d55420bc655e6ae13733c62c29552e19e17f591e6e34c65bc85b686be1570f86d3cb95b74b228545493a03de31746c086701b3a3d70d571ac2a41c02430a1ecfd11c3b3d0fb8eaba463165036f6c7fa0230e7a1723e01194960e9eacdb86cf27842a76f1046107e0f7c70d936e3dd1ae3d31e6f26f192fadd814706e0d0441dcbc3fbd3a4da80724042947be7a0795a4f9a858793b3808545ffa81f9847e3c19d7f741fbe9dad421353ae5350bc9b9f016fe54a2b7c78b2e5b396e3c739c63f7c1839015f98eb648e0da80d763bd126fc4db0295ba83099e74702da89c112b4575be51e2a4e4b920df771ad1f2ea27fe558a89c4b2657f15799737433508c7a719524cd4034910d30343696fd0cb002342ac206b83d3861b38d98400020654c8f6c7316d1892728cfa14917cc668154d2fca2842fa4674 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0120Part00.lo_sum,
    Row0120Part01.lo_sum,
    Row0120Part02.lo_sum,
    Row0120Part03.lo_sum,
    Row0120Part04.lo_sum,
    Row0120Part05.lo_sum,
    Row0120Part06.lo_sum,
    Row0120Part07.lo_sum,
    Row0120Part08.lo_sum,
    Row0120Part09.lo_sum,
    Row0120Part10.lo_sum,
    Row0120Part11.lo_sum,
    Row0120Part12.lo_sum,
    Row0120Part13.lo_sum,
    Row0120Part14.lo_sum,
    Row0120Part15.lo_sum,
    Row0120Part16.lo_sum,
    Row0120Part17.lo_sum,
    Row0120Part18.lo_sum,
    Row0120Part19.lo_sum,
    Row0120Part20.lo_sum,
    Row0120Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0120Part00.hi⟩,
  ⟨highNodesPart01, Row0120Part01.hi⟩,
  ⟨highNodesPart02, Row0120Part02.hi⟩,
  ⟨highNodesPart03, Row0120Part03.hi⟩,
  ⟨highNodesPart04, Row0120Part04.hi⟩,
  ⟨highNodesPart05, Row0120Part05.hi⟩,
  ⟨highNodesPart06, Row0120Part06.hi⟩,
  ⟨highNodesPart07, Row0120Part07.hi⟩,
  ⟨highNodesPart08, Row0120Part08.hi⟩,
  ⟨highNodesPart09, Row0120Part09.hi⟩,
  ⟨highNodesPart10, Row0120Part10.hi⟩,
  ⟨highNodesPart11, Row0120Part11.hi⟩,
  ⟨highNodesPart12, Row0120Part12.hi⟩,
  ⟨highNodesPart13, Row0120Part13.hi⟩,
  ⟨highNodesPart14, Row0120Part14.hi⟩,
  ⟨highNodesPart15, Row0120Part15.hi⟩,
  ⟨highNodesPart16, Row0120Part16.hi⟩,
  ⟨highNodesPart17, Row0120Part17.hi⟩,
  ⟨highNodesPart18, Row0120Part18.hi⟩,
  ⟨highNodesPart19, Row0120Part19.hi⟩,
  ⟨highNodesPart20, Row0120Part20.hi⟩,
  ⟨highNodesPart21, Row0120Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc421cb1f61c18df801085814973442f757721246f99264aad3467c7c682b261d37b185e827aa623b49e27c3c9471a17c5eb96445e04693bd90b86481705be79572027dc064154b5140c939d5127ec40260906143ad4816e5a1d8533a33b2faa45edb94d3caf6bf84e34fb9f798892d6657cea6e6980071588169d55420bc655e6ae13733c62c29552e19e17f591e6e34c65bc85b686be1570f86d3cb95b74b228545493a03de31746c086701b3a3d70d571ac2a41c02430a1ecfd11c3b3d0fb8eaba463165036f6c7fa0230e7a1723e01194960e9eacdb86cf27842a76f1046107e0f7c70d936e3dd1ae3d31e6f26f192fadd814706e0d0441dcbc3fbd3a4da80724042947be7a0795a4f9a858793b3808545ffa81f9847e3c19d7f741fbe9dad421353ae5350bc9b9f016fe54a2b7c78b2e5b396e3c739c63f7c1839015f98eb648e0da80d763bd126fc4db0295ba83099e74702da89c112b4575be51e2a4e4b920df771ad1f2ea27fe558a89c4b2657f15799737433508c7a719524cd4034910d30343696fd0cb002342ac206b83d3861b38d98400020654c8f6c7316d1892728cfa14917cc668154d2fca2842fa4679 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0120Part00.hi_sum,
    Row0120Part01.hi_sum,
    Row0120Part02.hi_sum,
    Row0120Part03.hi_sum,
    Row0120Part04.hi_sum,
    Row0120Part05.hi_sum,
    Row0120Part06.hi_sum,
    Row0120Part07.hi_sum,
    Row0120Part08.hi_sum,
    Row0120Part09.hi_sum,
    Row0120Part10.hi_sum,
    Row0120Part11.hi_sum,
    Row0120Part12.hi_sum,
    Row0120Part13.hi_sum,
    Row0120Part14.hi_sum,
    Row0120Part15.hi_sum,
    Row0120Part16.hi_sum,
    Row0120Part17.hi_sum,
    Row0120Part18.hi_sum,
    Row0120Part19.hi_sum,
    Row0120Part20.hi_sum,
    Row0120Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (119 : Fin 1000) = true := by
  have hlo : (rowAt (119 : Fin 1000).val).lo = 0xc421cb1f61c18df801085814973442f757721246f99264aad3467c7c682b261d37b185e827aa623b49e27c3c9471a17c5eb96445e04693bd90b86481705be79572027dc064154b5140c939d5127ec40260906143ad4816e5a1d8533a33b2faa45edb94d3caf6bf84e34fb9f798892d6657cea6e6980071588169d55420bc655e6ae13733c62c29552e19e17f591e6e34c65bc85b686be1570f86d3cb95b74b228545493a03de31746c086701b3a3d70d571ac2a41c02430a1ecfd11c3b3d0fb8eaba463165036f6c7fa0230e7a1723e01194960e9eacdb86cf27842a76f1046107e0f7c70d936e3dd1ae3d31e6f26f192fadd814706e0d0441dcbc3fbd3a4da80724042947be7a0795a4f9a858793b3808545ffa81f9847e3c19d7f741fbe9dad421353ae5350bc9b9f016fe54a2b7c78b2e5b396e3c739c63f7c1839015f98eb648e0da80d763bd126fc4db0295ba83099e74702da89c112b4575be51e2a4e4b920df771ad1f2ea27fe558a89c4b2657f15799737433508c7a719524cd4034910d30343696fd0cb002342ac206b83d3861b38d98400020654c8f6c7316d1892728cfa14917cc668154d2fca2842fa4674 := by decide +kernel
  have hden : bracketDen (focusAt (119 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc421cb1f61c18df801085814973442f757721246f99264aad3467c7c682b261d37b185e827aa623b49e27c3c9471a17c5eb96445e04693bd90b86481705be79572027dc064154b5140c939d5127ec40260906143ad4816e5a1d8533a33b2faa45edb94d3caf6bf84e34fb9f798892d6657cea6e6980071588169d55420bc655e6ae13733c62c29552e19e17f591e6e34c65bc85b686be1570f86d3cb95b74b228545493a03de31746c086701b3a3d70d571ac2a41c02430a1ecfd11c3b3d0fb8eaba463165036f6c7fa0230e7a1723e01194960e9eacdb86cf27842a76f1046107e0f7c70d936e3dd1ae3d31e6f26f192fadd814706e0d0441dcbc3fbd3a4da80724042947be7a0795a4f9a858793b3808545ffa81f9847e3c19d7f741fbe9dad421353ae5350bc9b9f016fe54a2b7c78b2e5b396e3c739c63f7c1839015f98eb648e0da80d763bd126fc4db0295ba83099e74702da89c112b4575be51e2a4e4b920df771ad1f2ea27fe558a89c4b2657f15799737433508c7a719524cd4034910d30343696fd0cb002342ac206b83d3861b38d98400020654c8f6c7316d1892728cfa14917cc668154d2fca2842fa4674 : ℤ) + 5 = 0xc421cb1f61c18df801085814973442f757721246f99264aad3467c7c682b261d37b185e827aa623b49e27c3c9471a17c5eb96445e04693bd90b86481705be79572027dc064154b5140c939d5127ec40260906143ad4816e5a1d8533a33b2faa45edb94d3caf6bf84e34fb9f798892d6657cea6e6980071588169d55420bc655e6ae13733c62c29552e19e17f591e6e34c65bc85b686be1570f86d3cb95b74b228545493a03de31746c086701b3a3d70d571ac2a41c02430a1ecfd11c3b3d0fb8eaba463165036f6c7fa0230e7a1723e01194960e9eacdb86cf27842a76f1046107e0f7c70d936e3dd1ae3d31e6f26f192fadd814706e0d0441dcbc3fbd3a4da80724042947be7a0795a4f9a858793b3808545ffa81f9847e3c19d7f741fbe9dad421353ae5350bc9b9f016fe54a2b7c78b2e5b396e3c739c63f7c1839015f98eb648e0da80d763bd126fc4db0295ba83099e74702da89c112b4575be51e2a4e4b920df771ad1f2ea27fe558a89c4b2657f15799737433508c7a719524cd4034910d30343696fd0cb002342ac206b83d3861b38d98400020654c8f6c7316d1892728cfa14917cc668154d2fca2842fa4679 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0120 :
    betaHardy (catalogLo (119 : Fin 1000)) * betaHardy (catalogHi (119 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
