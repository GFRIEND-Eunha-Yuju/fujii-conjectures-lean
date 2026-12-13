import Fujii.HardyHigh.Row0041Part00
import Fujii.HardyHigh.Row0041Part01
import Fujii.HardyHigh.Row0041Part02
import Fujii.HardyHigh.Row0041Part03
import Fujii.HardyHigh.Row0041Part04
import Fujii.HardyHigh.Row0041Part05
import Fujii.HardyHigh.Row0041Part06
import Fujii.HardyHigh.Row0041Part07
import Fujii.HardyHigh.Row0041Part08
import Fujii.HardyHigh.Row0041Part09
import Fujii.HardyHigh.Row0041Part10
import Fujii.HardyHigh.Row0041Part11
import Fujii.HardyHigh.Row0041Part12
import Fujii.HardyHigh.Row0041Part13
import Fujii.HardyHigh.Row0041Part14
import Fujii.HardyHigh.Row0041Part15
import Fujii.HardyHigh.Row0041Part16
import Fujii.HardyHigh.Row0041Part17
import Fujii.HardyHigh.Row0041Part18
import Fujii.HardyHigh.Row0041Part19
import Fujii.HardyHigh.Row0041Part20
import Fujii.HardyHigh.Row0041Part21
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
  ⟨highNodesPart00, Row0041Part00.lo⟩,
  ⟨highNodesPart01, Row0041Part01.lo⟩,
  ⟨highNodesPart02, Row0041Part02.lo⟩,
  ⟨highNodesPart03, Row0041Part03.lo⟩,
  ⟨highNodesPart04, Row0041Part04.lo⟩,
  ⟨highNodesPart05, Row0041Part05.lo⟩,
  ⟨highNodesPart06, Row0041Part06.lo⟩,
  ⟨highNodesPart07, Row0041Part07.lo⟩,
  ⟨highNodesPart08, Row0041Part08.lo⟩,
  ⟨highNodesPart09, Row0041Part09.lo⟩,
  ⟨highNodesPart10, Row0041Part10.lo⟩,
  ⟨highNodesPart11, Row0041Part11.lo⟩,
  ⟨highNodesPart12, Row0041Part12.lo⟩,
  ⟨highNodesPart13, Row0041Part13.lo⟩,
  ⟨highNodesPart14, Row0041Part14.lo⟩,
  ⟨highNodesPart15, Row0041Part15.lo⟩,
  ⟨highNodesPart16, Row0041Part16.lo⟩,
  ⟨highNodesPart17, Row0041Part17.lo⟩,
  ⟨highNodesPart18, Row0041Part18.lo⟩,
  ⟨highNodesPart19, Row0041Part19.lo⟩,
  ⟨highNodesPart20, Row0041Part20.lo⟩,
  ⟨highNodesPart21, Row0041Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x54bb5356239af0dc9889dc86d95327ab57da67e7e56b59dc75a9ff383e8f23f4ad648981312dd68eae8a50174146c247cd024e2c6a778357a95c8ad315112e77514edc720868c3015f4de59629834ba06e434411f8c16340d975d277103b1d59db8d9670924d9013b969b6cc552b06de387a7529ff50638f2863128ab97f048220ac60a8ab2d4d2a0256838e1e3f53ddcf0870fc9cac53988546454bbe4d4b37e12e2e5a70a17de5eab924f3a74703b35b34406d39289b108c68cf9e6c589cc5a32c8d6440bafd95afcef270562d979a6a589eef5b1f7c11b8193049149cba4a4e1406549b255b22fe34262ce21a9638ba0d7f31da6e98c01ef3aa663b0f4cd414b7bfee3848106711e685dc20fe4b83f872d645c42b856f82937c7d51f5f665ae89d1f44375600bf79363857ec4e51587e779762dc5c6c694e08fcf1b5133261a6ea8eafc54f9e0b6dd1e0e059ad5258db07b63cbd7792357fd041a1ff547bf8b7b0974439a45c8d0757a53fd267e680320b16e4be09df094245be9118c87a9576563c2380371d7706ee17a48237cd3f6b065fd21cf238d3da258ea2609f891e647622f5f02c34ca8abdcde9a83d9814e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0041Part00.lo_sum,
    Row0041Part01.lo_sum,
    Row0041Part02.lo_sum,
    Row0041Part03.lo_sum,
    Row0041Part04.lo_sum,
    Row0041Part05.lo_sum,
    Row0041Part06.lo_sum,
    Row0041Part07.lo_sum,
    Row0041Part08.lo_sum,
    Row0041Part09.lo_sum,
    Row0041Part10.lo_sum,
    Row0041Part11.lo_sum,
    Row0041Part12.lo_sum,
    Row0041Part13.lo_sum,
    Row0041Part14.lo_sum,
    Row0041Part15.lo_sum,
    Row0041Part16.lo_sum,
    Row0041Part17.lo_sum,
    Row0041Part18.lo_sum,
    Row0041Part19.lo_sum,
    Row0041Part20.lo_sum,
    Row0041Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0041Part00.hi⟩,
  ⟨highNodesPart01, Row0041Part01.hi⟩,
  ⟨highNodesPart02, Row0041Part02.hi⟩,
  ⟨highNodesPart03, Row0041Part03.hi⟩,
  ⟨highNodesPart04, Row0041Part04.hi⟩,
  ⟨highNodesPart05, Row0041Part05.hi⟩,
  ⟨highNodesPart06, Row0041Part06.hi⟩,
  ⟨highNodesPart07, Row0041Part07.hi⟩,
  ⟨highNodesPart08, Row0041Part08.hi⟩,
  ⟨highNodesPart09, Row0041Part09.hi⟩,
  ⟨highNodesPart10, Row0041Part10.hi⟩,
  ⟨highNodesPart11, Row0041Part11.hi⟩,
  ⟨highNodesPart12, Row0041Part12.hi⟩,
  ⟨highNodesPart13, Row0041Part13.hi⟩,
  ⟨highNodesPart14, Row0041Part14.hi⟩,
  ⟨highNodesPart15, Row0041Part15.hi⟩,
  ⟨highNodesPart16, Row0041Part16.hi⟩,
  ⟨highNodesPart17, Row0041Part17.hi⟩,
  ⟨highNodesPart18, Row0041Part18.hi⟩,
  ⟨highNodesPart19, Row0041Part19.hi⟩,
  ⟨highNodesPart20, Row0041Part20.hi⟩,
  ⟨highNodesPart21, Row0041Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x54bb5356239af0dc9889dc86d95327ab57da67e7e56b59dc75a9ff383e8f23f4ad648981312dd68eae8a50174146c247cd024e2c6a778357a95c8ad315112e77514edc720868c3015f4de59629834ba06e434411f8c16340d975d277103b1d59db8d9670924d9013b969b6cc552b06de387a7529ff50638f2863128ab97f048220ac60a8ab2d4d2a0256838e1e3f53ddcf0870fc9cac53988546454bbe4d4b37e12e2e5a70a17de5eab924f3a74703b35b34406d39289b108c68cf9e6c589cc5a32c8d6440bafd95afcef270562d979a6a589eef5b1f7c11b8193049149cba4a4e1406549b255b22fe34262ce21a9638ba0d7f31da6e98c01ef3aa663b0f4cd414b7bfee3848106711e685dc20fe4b83f872d645c42b856f82937c7d51f5f665ae89d1f44375600bf79363857ec4e51587e779762dc5c6c694e08fcf1b5133261a6ea8eafc54f9e0b6dd1e0e059ad5258db07b63cbd7792357fd041a1ff547bf8b7b0974439a45c8d0757a53fd267e680320b16e4be09df094245be9118c87a9576563c2380371d7706ee17a48237cd3f6b065fd21cf238d3da258ea2609f891e647622f5f02c34ca8abdcde9a83d98153 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0041Part00.hi_sum,
    Row0041Part01.hi_sum,
    Row0041Part02.hi_sum,
    Row0041Part03.hi_sum,
    Row0041Part04.hi_sum,
    Row0041Part05.hi_sum,
    Row0041Part06.hi_sum,
    Row0041Part07.hi_sum,
    Row0041Part08.hi_sum,
    Row0041Part09.hi_sum,
    Row0041Part10.hi_sum,
    Row0041Part11.hi_sum,
    Row0041Part12.hi_sum,
    Row0041Part13.hi_sum,
    Row0041Part14.hi_sum,
    Row0041Part15.hi_sum,
    Row0041Part16.hi_sum,
    Row0041Part17.hi_sum,
    Row0041Part18.hi_sum,
    Row0041Part19.hi_sum,
    Row0041Part20.hi_sum,
    Row0041Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (40 : Fin 1000) = true := by
  have hlo : (rowAt (40 : Fin 1000).val).lo = 0x54bb5356239af0dc9889dc86d95327ab57da67e7e56b59dc75a9ff383e8f23f4ad648981312dd68eae8a50174146c247cd024e2c6a778357a95c8ad315112e77514edc720868c3015f4de59629834ba06e434411f8c16340d975d277103b1d59db8d9670924d9013b969b6cc552b06de387a7529ff50638f2863128ab97f048220ac60a8ab2d4d2a0256838e1e3f53ddcf0870fc9cac53988546454bbe4d4b37e12e2e5a70a17de5eab924f3a74703b35b34406d39289b108c68cf9e6c589cc5a32c8d6440bafd95afcef270562d979a6a589eef5b1f7c11b8193049149cba4a4e1406549b255b22fe34262ce21a9638ba0d7f31da6e98c01ef3aa663b0f4cd414b7bfee3848106711e685dc20fe4b83f872d645c42b856f82937c7d51f5f665ae89d1f44375600bf79363857ec4e51587e779762dc5c6c694e08fcf1b5133261a6ea8eafc54f9e0b6dd1e0e059ad5258db07b63cbd7792357fd041a1ff547bf8b7b0974439a45c8d0757a53fd267e680320b16e4be09df094245be9118c87a9576563c2380371d7706ee17a48237cd3f6b065fd21cf238d3da258ea2609f891e647622f5f02c34ca8abdcde9a83d9814e := by decide +kernel
  have hden : bracketDen (focusAt (40 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x54bb5356239af0dc9889dc86d95327ab57da67e7e56b59dc75a9ff383e8f23f4ad648981312dd68eae8a50174146c247cd024e2c6a778357a95c8ad315112e77514edc720868c3015f4de59629834ba06e434411f8c16340d975d277103b1d59db8d9670924d9013b969b6cc552b06de387a7529ff50638f2863128ab97f048220ac60a8ab2d4d2a0256838e1e3f53ddcf0870fc9cac53988546454bbe4d4b37e12e2e5a70a17de5eab924f3a74703b35b34406d39289b108c68cf9e6c589cc5a32c8d6440bafd95afcef270562d979a6a589eef5b1f7c11b8193049149cba4a4e1406549b255b22fe34262ce21a9638ba0d7f31da6e98c01ef3aa663b0f4cd414b7bfee3848106711e685dc20fe4b83f872d645c42b856f82937c7d51f5f665ae89d1f44375600bf79363857ec4e51587e779762dc5c6c694e08fcf1b5133261a6ea8eafc54f9e0b6dd1e0e059ad5258db07b63cbd7792357fd041a1ff547bf8b7b0974439a45c8d0757a53fd267e680320b16e4be09df094245be9118c87a9576563c2380371d7706ee17a48237cd3f6b065fd21cf238d3da258ea2609f891e647622f5f02c34ca8abdcde9a83d9814e : ℤ) + 5 = 0x54bb5356239af0dc9889dc86d95327ab57da67e7e56b59dc75a9ff383e8f23f4ad648981312dd68eae8a50174146c247cd024e2c6a778357a95c8ad315112e77514edc720868c3015f4de59629834ba06e434411f8c16340d975d277103b1d59db8d9670924d9013b969b6cc552b06de387a7529ff50638f2863128ab97f048220ac60a8ab2d4d2a0256838e1e3f53ddcf0870fc9cac53988546454bbe4d4b37e12e2e5a70a17de5eab924f3a74703b35b34406d39289b108c68cf9e6c589cc5a32c8d6440bafd95afcef270562d979a6a589eef5b1f7c11b8193049149cba4a4e1406549b255b22fe34262ce21a9638ba0d7f31da6e98c01ef3aa663b0f4cd414b7bfee3848106711e685dc20fe4b83f872d645c42b856f82937c7d51f5f665ae89d1f44375600bf79363857ec4e51587e779762dc5c6c694e08fcf1b5133261a6ea8eafc54f9e0b6dd1e0e059ad5258db07b63cbd7792357fd041a1ff547bf8b7b0974439a45c8d0757a53fd267e680320b16e4be09df094245be9118c87a9576563c2380371d7706ee17a48237cd3f6b065fd21cf238d3da258ea2609f891e647622f5f02c34ca8abdcde9a83d98153 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0041 :
    betaHardy (catalogLo (40 : Fin 1000)) * betaHardy (catalogHi (40 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
