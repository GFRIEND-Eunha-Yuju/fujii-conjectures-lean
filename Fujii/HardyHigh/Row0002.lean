import Fujii.HardyHigh.Row0002Part00
import Fujii.HardyHigh.Row0002Part01
import Fujii.HardyHigh.Row0002Part02
import Fujii.HardyHigh.Row0002Part03
import Fujii.HardyHigh.Row0002Part04
import Fujii.HardyHigh.Row0002Part05
import Fujii.HardyHigh.Row0002Part06
import Fujii.HardyHigh.Row0002Part07
import Fujii.HardyHigh.Row0002Part08
import Fujii.HardyHigh.Row0002Part09
import Fujii.HardyHigh.Row0002Part10
import Fujii.HardyHigh.Row0002Part11
import Fujii.HardyHigh.Row0002Part12
import Fujii.HardyHigh.Row0002Part13
import Fujii.HardyHigh.Row0002Part14
import Fujii.HardyHigh.Row0002Part15
import Fujii.HardyHigh.Row0002Part16
import Fujii.HardyHigh.Row0002Part17
import Fujii.HardyHigh.Row0002Part18
import Fujii.HardyHigh.Row0002Part19
import Fujii.HardyHigh.Row0002Part20
import Fujii.HardyHigh.Row0002Part21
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
  ⟨highNodesPart00, Row0002Part00.lo⟩,
  ⟨highNodesPart01, Row0002Part01.lo⟩,
  ⟨highNodesPart02, Row0002Part02.lo⟩,
  ⟨highNodesPart03, Row0002Part03.lo⟩,
  ⟨highNodesPart04, Row0002Part04.lo⟩,
  ⟨highNodesPart05, Row0002Part05.lo⟩,
  ⟨highNodesPart06, Row0002Part06.lo⟩,
  ⟨highNodesPart07, Row0002Part07.lo⟩,
  ⟨highNodesPart08, Row0002Part08.lo⟩,
  ⟨highNodesPart09, Row0002Part09.lo⟩,
  ⟨highNodesPart10, Row0002Part10.lo⟩,
  ⟨highNodesPart11, Row0002Part11.lo⟩,
  ⟨highNodesPart12, Row0002Part12.lo⟩,
  ⟨highNodesPart13, Row0002Part13.lo⟩,
  ⟨highNodesPart14, Row0002Part14.lo⟩,
  ⟨highNodesPart15, Row0002Part15.lo⟩,
  ⟨highNodesPart16, Row0002Part16.lo⟩,
  ⟨highNodesPart17, Row0002Part17.lo⟩,
  ⟨highNodesPart18, Row0002Part18.lo⟩,
  ⟨highNodesPart19, Row0002Part19.lo⟩,
  ⟨highNodesPart20, Row0002Part20.lo⟩,
  ⟨highNodesPart21, Row0002Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa3e67bb0c219e78cabb879516b75f81a714635f0ac097429034bd0d104907448fdd9d5b9a674efd0b24e15d435a7bd9f2ebc2d20f985164aede0c80aa1e6b330f472079d419c59d9eaf1873faec96f78b5c0fa7b90f9761adee1d767fa1486ae07c622a6adc8236409696dc99c37179cdb4e48a8bc5137c82530b55596bbad2fc29f871dcfe7f5d81bd2fc1d7dae7e79761a247af210e58aa4dfcf64d3426c57640eb7b9434f3682f58c4e8ab31134780e1fbf29042c2a555a81a89a89c0914b2b8ba39a796cd345a676d3fe95ed34575e5174282e9b1327ed86a70eeaecc9b45208ddda775155d83534e0a724f6597b086433d4acaf9e619bcd69c27df84d162db1233f58f428dee39d87a7c2771e4818ecbe5a2f9f534a5ee3b0c2fb77b4bd4a9f3c771dfa83e595ef5612a3469c96afaa8567c01039dd9ed920f3d2184def6995e88033927285809a1189a988975a894c642fa4e76c09fedfcf8a52c55cd81db6caf993c467f7b78555d6ba0f64894ad4b3d75bd4ee0748b20b07235f3a53dbfb4516c598880035626bfcd692bdd992f1ad953caf06e0074b165479b2a9b49136bc21f5021f1019e60ec13ef2c8d2a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0002Part00.lo_sum,
    Row0002Part01.lo_sum,
    Row0002Part02.lo_sum,
    Row0002Part03.lo_sum,
    Row0002Part04.lo_sum,
    Row0002Part05.lo_sum,
    Row0002Part06.lo_sum,
    Row0002Part07.lo_sum,
    Row0002Part08.lo_sum,
    Row0002Part09.lo_sum,
    Row0002Part10.lo_sum,
    Row0002Part11.lo_sum,
    Row0002Part12.lo_sum,
    Row0002Part13.lo_sum,
    Row0002Part14.lo_sum,
    Row0002Part15.lo_sum,
    Row0002Part16.lo_sum,
    Row0002Part17.lo_sum,
    Row0002Part18.lo_sum,
    Row0002Part19.lo_sum,
    Row0002Part20.lo_sum,
    Row0002Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0002Part00.hi⟩,
  ⟨highNodesPart01, Row0002Part01.hi⟩,
  ⟨highNodesPart02, Row0002Part02.hi⟩,
  ⟨highNodesPart03, Row0002Part03.hi⟩,
  ⟨highNodesPart04, Row0002Part04.hi⟩,
  ⟨highNodesPart05, Row0002Part05.hi⟩,
  ⟨highNodesPart06, Row0002Part06.hi⟩,
  ⟨highNodesPart07, Row0002Part07.hi⟩,
  ⟨highNodesPart08, Row0002Part08.hi⟩,
  ⟨highNodesPart09, Row0002Part09.hi⟩,
  ⟨highNodesPart10, Row0002Part10.hi⟩,
  ⟨highNodesPart11, Row0002Part11.hi⟩,
  ⟨highNodesPart12, Row0002Part12.hi⟩,
  ⟨highNodesPart13, Row0002Part13.hi⟩,
  ⟨highNodesPart14, Row0002Part14.hi⟩,
  ⟨highNodesPart15, Row0002Part15.hi⟩,
  ⟨highNodesPart16, Row0002Part16.hi⟩,
  ⟨highNodesPart17, Row0002Part17.hi⟩,
  ⟨highNodesPart18, Row0002Part18.hi⟩,
  ⟨highNodesPart19, Row0002Part19.hi⟩,
  ⟨highNodesPart20, Row0002Part20.hi⟩,
  ⟨highNodesPart21, Row0002Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa3e67bb0c219e78cabb879516b75f81a714635f0ac097429034bd0d104907448fdd9d5b9a674efd0b24e15d435a7bd9f2ebc2d20f985164aede0c80aa1e6b330f472079d419c59d9eaf1873faec96f78b5c0fa7b90f9761adee1d767fa1486ae07c622a6adc8236409696dc99c37179cdb4e48a8bc5137c82530b55596bbad2fc29f871dcfe7f5d81bd2fc1d7dae7e79761a247af210e58aa4dfcf64d3426c57640eb7b9434f3682f58c4e8ab31134780e1fbf29042c2a555a81a89a89c0914b2b8ba39a796cd345a676d3fe95ed34575e5174282e9b1327ed86a70eeaecc9b45208ddda775155d83534e0a724f6597b086433d4acaf9e619bcd69c27df84d162db1233f58f428dee39d87a7c2771e4818ecbe5a2f9f534a5ee3b0c2fb77b4bd4a9f3c771dfa83e595ef5612a3469c96afaa8567c01039dd9ed920f3d2184def6995e88033927285809a1189a988975a894c642fa4e76c09fedfcf8a52c55cd81db6caf993c467f7b78555d6ba0f64894ad4b3d75bd4ee0748b20b07235f3a53dbfb4516c598880035626bfcd692bdd992f1ad953caf06e0074b165479b2a9b49136bc21f5021f1019e60ec13ef2c8d2f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0002Part00.hi_sum,
    Row0002Part01.hi_sum,
    Row0002Part02.hi_sum,
    Row0002Part03.hi_sum,
    Row0002Part04.hi_sum,
    Row0002Part05.hi_sum,
    Row0002Part06.hi_sum,
    Row0002Part07.hi_sum,
    Row0002Part08.hi_sum,
    Row0002Part09.hi_sum,
    Row0002Part10.hi_sum,
    Row0002Part11.hi_sum,
    Row0002Part12.hi_sum,
    Row0002Part13.hi_sum,
    Row0002Part14.hi_sum,
    Row0002Part15.hi_sum,
    Row0002Part16.hi_sum,
    Row0002Part17.hi_sum,
    Row0002Part18.hi_sum,
    Row0002Part19.hi_sum,
    Row0002Part20.hi_sum,
    Row0002Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (1 : Fin 1000) = true := by
  have hlo : (rowAt (1 : Fin 1000).val).lo = 0xa3e67bb0c219e78cabb879516b75f81a714635f0ac097429034bd0d104907448fdd9d5b9a674efd0b24e15d435a7bd9f2ebc2d20f985164aede0c80aa1e6b330f472079d419c59d9eaf1873faec96f78b5c0fa7b90f9761adee1d767fa1486ae07c622a6adc8236409696dc99c37179cdb4e48a8bc5137c82530b55596bbad2fc29f871dcfe7f5d81bd2fc1d7dae7e79761a247af210e58aa4dfcf64d3426c57640eb7b9434f3682f58c4e8ab31134780e1fbf29042c2a555a81a89a89c0914b2b8ba39a796cd345a676d3fe95ed34575e5174282e9b1327ed86a70eeaecc9b45208ddda775155d83534e0a724f6597b086433d4acaf9e619bcd69c27df84d162db1233f58f428dee39d87a7c2771e4818ecbe5a2f9f534a5ee3b0c2fb77b4bd4a9f3c771dfa83e595ef5612a3469c96afaa8567c01039dd9ed920f3d2184def6995e88033927285809a1189a988975a894c642fa4e76c09fedfcf8a52c55cd81db6caf993c467f7b78555d6ba0f64894ad4b3d75bd4ee0748b20b07235f3a53dbfb4516c598880035626bfcd692bdd992f1ad953caf06e0074b165479b2a9b49136bc21f5021f1019e60ec13ef2c8d2a := by decide +kernel
  have hden : bracketDen (focusAt (1 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa3e67bb0c219e78cabb879516b75f81a714635f0ac097429034bd0d104907448fdd9d5b9a674efd0b24e15d435a7bd9f2ebc2d20f985164aede0c80aa1e6b330f472079d419c59d9eaf1873faec96f78b5c0fa7b90f9761adee1d767fa1486ae07c622a6adc8236409696dc99c37179cdb4e48a8bc5137c82530b55596bbad2fc29f871dcfe7f5d81bd2fc1d7dae7e79761a247af210e58aa4dfcf64d3426c57640eb7b9434f3682f58c4e8ab31134780e1fbf29042c2a555a81a89a89c0914b2b8ba39a796cd345a676d3fe95ed34575e5174282e9b1327ed86a70eeaecc9b45208ddda775155d83534e0a724f6597b086433d4acaf9e619bcd69c27df84d162db1233f58f428dee39d87a7c2771e4818ecbe5a2f9f534a5ee3b0c2fb77b4bd4a9f3c771dfa83e595ef5612a3469c96afaa8567c01039dd9ed920f3d2184def6995e88033927285809a1189a988975a894c642fa4e76c09fedfcf8a52c55cd81db6caf993c467f7b78555d6ba0f64894ad4b3d75bd4ee0748b20b07235f3a53dbfb4516c598880035626bfcd692bdd992f1ad953caf06e0074b165479b2a9b49136bc21f5021f1019e60ec13ef2c8d2a : ℤ) + 5 = 0xa3e67bb0c219e78cabb879516b75f81a714635f0ac097429034bd0d104907448fdd9d5b9a674efd0b24e15d435a7bd9f2ebc2d20f985164aede0c80aa1e6b330f472079d419c59d9eaf1873faec96f78b5c0fa7b90f9761adee1d767fa1486ae07c622a6adc8236409696dc99c37179cdb4e48a8bc5137c82530b55596bbad2fc29f871dcfe7f5d81bd2fc1d7dae7e79761a247af210e58aa4dfcf64d3426c57640eb7b9434f3682f58c4e8ab31134780e1fbf29042c2a555a81a89a89c0914b2b8ba39a796cd345a676d3fe95ed34575e5174282e9b1327ed86a70eeaecc9b45208ddda775155d83534e0a724f6597b086433d4acaf9e619bcd69c27df84d162db1233f58f428dee39d87a7c2771e4818ecbe5a2f9f534a5ee3b0c2fb77b4bd4a9f3c771dfa83e595ef5612a3469c96afaa8567c01039dd9ed920f3d2184def6995e88033927285809a1189a988975a894c642fa4e76c09fedfcf8a52c55cd81db6caf993c467f7b78555d6ba0f64894ad4b3d75bd4ee0748b20b07235f3a53dbfb4516c598880035626bfcd692bdd992f1ad953caf06e0074b165479b2a9b49136bc21f5021f1019e60ec13ef2c8d2f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0002 :
    betaHardy (catalogLo (1 : Fin 1000)) * betaHardy (catalogHi (1 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
