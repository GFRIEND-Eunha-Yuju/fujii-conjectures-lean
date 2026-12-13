import Fujii.HardyHigh.Row0153Part00
import Fujii.HardyHigh.Row0153Part01
import Fujii.HardyHigh.Row0153Part02
import Fujii.HardyHigh.Row0153Part03
import Fujii.HardyHigh.Row0153Part04
import Fujii.HardyHigh.Row0153Part05
import Fujii.HardyHigh.Row0153Part06
import Fujii.HardyHigh.Row0153Part07
import Fujii.HardyHigh.Row0153Part08
import Fujii.HardyHigh.Row0153Part09
import Fujii.HardyHigh.Row0153Part10
import Fujii.HardyHigh.Row0153Part11
import Fujii.HardyHigh.Row0153Part12
import Fujii.HardyHigh.Row0153Part13
import Fujii.HardyHigh.Row0153Part14
import Fujii.HardyHigh.Row0153Part15
import Fujii.HardyHigh.Row0153Part16
import Fujii.HardyHigh.Row0153Part17
import Fujii.HardyHigh.Row0153Part18
import Fujii.HardyHigh.Row0153Part19
import Fujii.HardyHigh.Row0153Part20
import Fujii.HardyHigh.Row0153Part21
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
  ⟨highNodesPart00, Row0153Part00.lo⟩,
  ⟨highNodesPart01, Row0153Part01.lo⟩,
  ⟨highNodesPart02, Row0153Part02.lo⟩,
  ⟨highNodesPart03, Row0153Part03.lo⟩,
  ⟨highNodesPart04, Row0153Part04.lo⟩,
  ⟨highNodesPart05, Row0153Part05.lo⟩,
  ⟨highNodesPart06, Row0153Part06.lo⟩,
  ⟨highNodesPart07, Row0153Part07.lo⟩,
  ⟨highNodesPart08, Row0153Part08.lo⟩,
  ⟨highNodesPart09, Row0153Part09.lo⟩,
  ⟨highNodesPart10, Row0153Part10.lo⟩,
  ⟨highNodesPart11, Row0153Part11.lo⟩,
  ⟨highNodesPart12, Row0153Part12.lo⟩,
  ⟨highNodesPart13, Row0153Part13.lo⟩,
  ⟨highNodesPart14, Row0153Part14.lo⟩,
  ⟨highNodesPart15, Row0153Part15.lo⟩,
  ⟨highNodesPart16, Row0153Part16.lo⟩,
  ⟨highNodesPart17, Row0153Part17.lo⟩,
  ⟨highNodesPart18, Row0153Part18.lo⟩,
  ⟨highNodesPart19, Row0153Part19.lo⟩,
  ⟨highNodesPart20, Row0153Part20.lo⟩,
  ⟨highNodesPart21, Row0153Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xee89803da7ee1fc84e7fcd1cc2a05bff2cad7dc8d1eee7474f286ceb9add3c05b332817abba8a25adc541fc578bc475a741f98c188ecd5161bb3213dbb7ff51757a0795ac05ec241431e065d2b65a96cd50e458ba799bac386ad5f3b171f2114e7195fa1e6f9634d7c15339fdecb592597ac99c6083f831de2106a4553c9cbb397232b5ce0222408f8e77dc2c9a9e1bcb5c0d4f0abc94e24d93515a81268865ad5543e9bf72c10157abcade523f71dcc224de19da29a07d58ecb1216d4602a02cea3d4b7c1a4c413d5e4b36d0393a4ffe86527a78744899902d81800d27bda288c06d7fa6ad664d38338d0971251e0d7eb947dd45fef4fa22670852d857c3e283509bce3086d662d328d6c56186bcdc0a78165358dc1962f3a9a2c1fdb8c5f7b82a0649dbd588956c1c45fc0416929e1130392cdb0e444c0476566b9783b32922e069510895e5f87b5c2bed1a060a32b183eaa29af5d91a0afeaa5f61de1e06fc98d40e3d88bb50218e822a22249385b922cae05fbf725c68ceba7d9cb4122351f92d57dc1cf24a74b89071770d6a741d45ba33df093189ee5c97a7301e100b72fa0c274a11f116f78036d546685a3fd21 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0153Part00.lo_sum,
    Row0153Part01.lo_sum,
    Row0153Part02.lo_sum,
    Row0153Part03.lo_sum,
    Row0153Part04.lo_sum,
    Row0153Part05.lo_sum,
    Row0153Part06.lo_sum,
    Row0153Part07.lo_sum,
    Row0153Part08.lo_sum,
    Row0153Part09.lo_sum,
    Row0153Part10.lo_sum,
    Row0153Part11.lo_sum,
    Row0153Part12.lo_sum,
    Row0153Part13.lo_sum,
    Row0153Part14.lo_sum,
    Row0153Part15.lo_sum,
    Row0153Part16.lo_sum,
    Row0153Part17.lo_sum,
    Row0153Part18.lo_sum,
    Row0153Part19.lo_sum,
    Row0153Part20.lo_sum,
    Row0153Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0153Part00.hi⟩,
  ⟨highNodesPart01, Row0153Part01.hi⟩,
  ⟨highNodesPart02, Row0153Part02.hi⟩,
  ⟨highNodesPart03, Row0153Part03.hi⟩,
  ⟨highNodesPart04, Row0153Part04.hi⟩,
  ⟨highNodesPart05, Row0153Part05.hi⟩,
  ⟨highNodesPart06, Row0153Part06.hi⟩,
  ⟨highNodesPart07, Row0153Part07.hi⟩,
  ⟨highNodesPart08, Row0153Part08.hi⟩,
  ⟨highNodesPart09, Row0153Part09.hi⟩,
  ⟨highNodesPart10, Row0153Part10.hi⟩,
  ⟨highNodesPart11, Row0153Part11.hi⟩,
  ⟨highNodesPart12, Row0153Part12.hi⟩,
  ⟨highNodesPart13, Row0153Part13.hi⟩,
  ⟨highNodesPart14, Row0153Part14.hi⟩,
  ⟨highNodesPart15, Row0153Part15.hi⟩,
  ⟨highNodesPart16, Row0153Part16.hi⟩,
  ⟨highNodesPart17, Row0153Part17.hi⟩,
  ⟨highNodesPart18, Row0153Part18.hi⟩,
  ⟨highNodesPart19, Row0153Part19.hi⟩,
  ⟨highNodesPart20, Row0153Part20.hi⟩,
  ⟨highNodesPart21, Row0153Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xee89803da7ee1fc84e7fcd1cc2a05bff2cad7dc8d1eee7474f286ceb9add3c05b332817abba8a25adc541fc578bc475a741f98c188ecd5161bb3213dbb7ff51757a0795ac05ec241431e065d2b65a96cd50e458ba799bac386ad5f3b171f2114e7195fa1e6f9634d7c15339fdecb592597ac99c6083f831de2106a4553c9cbb397232b5ce0222408f8e77dc2c9a9e1bcb5c0d4f0abc94e24d93515a81268865ad5543e9bf72c10157abcade523f71dcc224de19da29a07d58ecb1216d4602a02cea3d4b7c1a4c413d5e4b36d0393a4ffe86527a78744899902d81800d27bda288c06d7fa6ad664d38338d0971251e0d7eb947dd45fef4fa22670852d857c3e283509bce3086d662d328d6c56186bcdc0a78165358dc1962f3a9a2c1fdb8c5f7b82a0649dbd588956c1c45fc0416929e1130392cdb0e444c0476566b9783b32922e069510895e5f87b5c2bed1a060a32b183eaa29af5d91a0afeaa5f61de1e06fc98d40e3d88bb50218e822a22249385b922cae05fbf725c68ceba7d9cb4122351f92d57dc1cf24a74b89071770d6a741d45ba33df093189ee5c97a7301e100b72fa0c274a11f116f78036d546685a3fd26 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0153Part00.hi_sum,
    Row0153Part01.hi_sum,
    Row0153Part02.hi_sum,
    Row0153Part03.hi_sum,
    Row0153Part04.hi_sum,
    Row0153Part05.hi_sum,
    Row0153Part06.hi_sum,
    Row0153Part07.hi_sum,
    Row0153Part08.hi_sum,
    Row0153Part09.hi_sum,
    Row0153Part10.hi_sum,
    Row0153Part11.hi_sum,
    Row0153Part12.hi_sum,
    Row0153Part13.hi_sum,
    Row0153Part14.hi_sum,
    Row0153Part15.hi_sum,
    Row0153Part16.hi_sum,
    Row0153Part17.hi_sum,
    Row0153Part18.hi_sum,
    Row0153Part19.hi_sum,
    Row0153Part20.hi_sum,
    Row0153Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (152 : Fin 1000) = true := by
  have hlo : (rowAt (152 : Fin 1000).val).lo = 0xee89803da7ee1fc84e7fcd1cc2a05bff2cad7dc8d1eee7474f286ceb9add3c05b332817abba8a25adc541fc578bc475a741f98c188ecd5161bb3213dbb7ff51757a0795ac05ec241431e065d2b65a96cd50e458ba799bac386ad5f3b171f2114e7195fa1e6f9634d7c15339fdecb592597ac99c6083f831de2106a4553c9cbb397232b5ce0222408f8e77dc2c9a9e1bcb5c0d4f0abc94e24d93515a81268865ad5543e9bf72c10157abcade523f71dcc224de19da29a07d58ecb1216d4602a02cea3d4b7c1a4c413d5e4b36d0393a4ffe86527a78744899902d81800d27bda288c06d7fa6ad664d38338d0971251e0d7eb947dd45fef4fa22670852d857c3e283509bce3086d662d328d6c56186bcdc0a78165358dc1962f3a9a2c1fdb8c5f7b82a0649dbd588956c1c45fc0416929e1130392cdb0e444c0476566b9783b32922e069510895e5f87b5c2bed1a060a32b183eaa29af5d91a0afeaa5f61de1e06fc98d40e3d88bb50218e822a22249385b922cae05fbf725c68ceba7d9cb4122351f92d57dc1cf24a74b89071770d6a741d45ba33df093189ee5c97a7301e100b72fa0c274a11f116f78036d546685a3fd21 := by decide +kernel
  have hden : bracketDen (focusAt (152 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xee89803da7ee1fc84e7fcd1cc2a05bff2cad7dc8d1eee7474f286ceb9add3c05b332817abba8a25adc541fc578bc475a741f98c188ecd5161bb3213dbb7ff51757a0795ac05ec241431e065d2b65a96cd50e458ba799bac386ad5f3b171f2114e7195fa1e6f9634d7c15339fdecb592597ac99c6083f831de2106a4553c9cbb397232b5ce0222408f8e77dc2c9a9e1bcb5c0d4f0abc94e24d93515a81268865ad5543e9bf72c10157abcade523f71dcc224de19da29a07d58ecb1216d4602a02cea3d4b7c1a4c413d5e4b36d0393a4ffe86527a78744899902d81800d27bda288c06d7fa6ad664d38338d0971251e0d7eb947dd45fef4fa22670852d857c3e283509bce3086d662d328d6c56186bcdc0a78165358dc1962f3a9a2c1fdb8c5f7b82a0649dbd588956c1c45fc0416929e1130392cdb0e444c0476566b9783b32922e069510895e5f87b5c2bed1a060a32b183eaa29af5d91a0afeaa5f61de1e06fc98d40e3d88bb50218e822a22249385b922cae05fbf725c68ceba7d9cb4122351f92d57dc1cf24a74b89071770d6a741d45ba33df093189ee5c97a7301e100b72fa0c274a11f116f78036d546685a3fd21 : ℤ) + 5 = 0xee89803da7ee1fc84e7fcd1cc2a05bff2cad7dc8d1eee7474f286ceb9add3c05b332817abba8a25adc541fc578bc475a741f98c188ecd5161bb3213dbb7ff51757a0795ac05ec241431e065d2b65a96cd50e458ba799bac386ad5f3b171f2114e7195fa1e6f9634d7c15339fdecb592597ac99c6083f831de2106a4553c9cbb397232b5ce0222408f8e77dc2c9a9e1bcb5c0d4f0abc94e24d93515a81268865ad5543e9bf72c10157abcade523f71dcc224de19da29a07d58ecb1216d4602a02cea3d4b7c1a4c413d5e4b36d0393a4ffe86527a78744899902d81800d27bda288c06d7fa6ad664d38338d0971251e0d7eb947dd45fef4fa22670852d857c3e283509bce3086d662d328d6c56186bcdc0a78165358dc1962f3a9a2c1fdb8c5f7b82a0649dbd588956c1c45fc0416929e1130392cdb0e444c0476566b9783b32922e069510895e5f87b5c2bed1a060a32b183eaa29af5d91a0afeaa5f61de1e06fc98d40e3d88bb50218e822a22249385b922cae05fbf725c68ceba7d9cb4122351f92d57dc1cf24a74b89071770d6a741d45ba33df093189ee5c97a7301e100b72fa0c274a11f116f78036d546685a3fd26 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0153 :
    betaHardy (catalogLo (152 : Fin 1000)) * betaHardy (catalogHi (152 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
