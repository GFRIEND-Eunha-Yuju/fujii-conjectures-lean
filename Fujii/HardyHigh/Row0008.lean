import Fujii.HardyHigh.Row0008Part00
import Fujii.HardyHigh.Row0008Part01
import Fujii.HardyHigh.Row0008Part02
import Fujii.HardyHigh.Row0008Part03
import Fujii.HardyHigh.Row0008Part04
import Fujii.HardyHigh.Row0008Part05
import Fujii.HardyHigh.Row0008Part06
import Fujii.HardyHigh.Row0008Part07
import Fujii.HardyHigh.Row0008Part08
import Fujii.HardyHigh.Row0008Part09
import Fujii.HardyHigh.Row0008Part10
import Fujii.HardyHigh.Row0008Part11
import Fujii.HardyHigh.Row0008Part12
import Fujii.HardyHigh.Row0008Part13
import Fujii.HardyHigh.Row0008Part14
import Fujii.HardyHigh.Row0008Part15
import Fujii.HardyHigh.Row0008Part16
import Fujii.HardyHigh.Row0008Part17
import Fujii.HardyHigh.Row0008Part18
import Fujii.HardyHigh.Row0008Part19
import Fujii.HardyHigh.Row0008Part20
import Fujii.HardyHigh.Row0008Part21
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
  ⟨highNodesPart00, Row0008Part00.lo⟩,
  ⟨highNodesPart01, Row0008Part01.lo⟩,
  ⟨highNodesPart02, Row0008Part02.lo⟩,
  ⟨highNodesPart03, Row0008Part03.lo⟩,
  ⟨highNodesPart04, Row0008Part04.lo⟩,
  ⟨highNodesPart05, Row0008Part05.lo⟩,
  ⟨highNodesPart06, Row0008Part06.lo⟩,
  ⟨highNodesPart07, Row0008Part07.lo⟩,
  ⟨highNodesPart08, Row0008Part08.lo⟩,
  ⟨highNodesPart09, Row0008Part09.lo⟩,
  ⟨highNodesPart10, Row0008Part10.lo⟩,
  ⟨highNodesPart11, Row0008Part11.lo⟩,
  ⟨highNodesPart12, Row0008Part12.lo⟩,
  ⟨highNodesPart13, Row0008Part13.lo⟩,
  ⟨highNodesPart14, Row0008Part14.lo⟩,
  ⟨highNodesPart15, Row0008Part15.lo⟩,
  ⟨highNodesPart16, Row0008Part16.lo⟩,
  ⟨highNodesPart17, Row0008Part17.lo⟩,
  ⟨highNodesPart18, Row0008Part18.lo⟩,
  ⟨highNodesPart19, Row0008Part19.lo⟩,
  ⟨highNodesPart20, Row0008Part20.lo⟩,
  ⟨highNodesPart21, Row0008Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x19ba8fc7f481868411a6acb6db1d769843c6e50fca9ade7d2d4d21addb42950224beca03b915ac9eda2e024c8332b801905adcfc58f15dd7992c294c1491ec4cfe0c6df61d27b3b49f247f70cfe578e1ef03c1ca5b8dba20308ea0521e98729393638197302c74734d335e84c8bda7d6758dc402df0d2494c03f78148a820cb5c4fb2dd1700648487e5ad250eeed8ffb2c3bf0648f40850b127ef8bb46899175304a1b1636c105bdb2e1d0eaa617ad7bbd507540a24fe8b42a6d573e0e2a09bfd557c0e8527f0b19f95690240e872a3169d8f5fadd955a32497256badef3f1b39189c440aed6b5581c8a8172389d624cb5acf6a75af946e7abcd1900ca0ae56472d16e70773218e5ceaf1b07d769f38e356e4ee7c4b9b37f2b3ac03854c32db2f0414979953b9c0be95fe0dd1491c57cc28e047b6b26661081fbe8562ef1f15bcc43988626ac9637ec9cb660b6bf018d4dcfc2ff57b1fc9f600a8c74d2961dfe883d339c49ae65c99fe6915b315aa0a853c51fd86d54b6b89f037b4c67569f89fd4353c25a614fac2c0a21339f653a7a9db6a84013c2cb6c3b9850046960242e28363eca12c031a6026af7499b9cb7a4ad (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0008Part00.lo_sum,
    Row0008Part01.lo_sum,
    Row0008Part02.lo_sum,
    Row0008Part03.lo_sum,
    Row0008Part04.lo_sum,
    Row0008Part05.lo_sum,
    Row0008Part06.lo_sum,
    Row0008Part07.lo_sum,
    Row0008Part08.lo_sum,
    Row0008Part09.lo_sum,
    Row0008Part10.lo_sum,
    Row0008Part11.lo_sum,
    Row0008Part12.lo_sum,
    Row0008Part13.lo_sum,
    Row0008Part14.lo_sum,
    Row0008Part15.lo_sum,
    Row0008Part16.lo_sum,
    Row0008Part17.lo_sum,
    Row0008Part18.lo_sum,
    Row0008Part19.lo_sum,
    Row0008Part20.lo_sum,
    Row0008Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0008Part00.hi⟩,
  ⟨highNodesPart01, Row0008Part01.hi⟩,
  ⟨highNodesPart02, Row0008Part02.hi⟩,
  ⟨highNodesPart03, Row0008Part03.hi⟩,
  ⟨highNodesPart04, Row0008Part04.hi⟩,
  ⟨highNodesPart05, Row0008Part05.hi⟩,
  ⟨highNodesPart06, Row0008Part06.hi⟩,
  ⟨highNodesPart07, Row0008Part07.hi⟩,
  ⟨highNodesPart08, Row0008Part08.hi⟩,
  ⟨highNodesPart09, Row0008Part09.hi⟩,
  ⟨highNodesPart10, Row0008Part10.hi⟩,
  ⟨highNodesPart11, Row0008Part11.hi⟩,
  ⟨highNodesPart12, Row0008Part12.hi⟩,
  ⟨highNodesPart13, Row0008Part13.hi⟩,
  ⟨highNodesPart14, Row0008Part14.hi⟩,
  ⟨highNodesPart15, Row0008Part15.hi⟩,
  ⟨highNodesPart16, Row0008Part16.hi⟩,
  ⟨highNodesPart17, Row0008Part17.hi⟩,
  ⟨highNodesPart18, Row0008Part18.hi⟩,
  ⟨highNodesPart19, Row0008Part19.hi⟩,
  ⟨highNodesPart20, Row0008Part20.hi⟩,
  ⟨highNodesPart21, Row0008Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x19ba8fc7f481868411a6acb6db1d769843c6e50fca9ade7d2d4d21addb42950224beca03b915ac9eda2e024c8332b801905adcfc58f15dd7992c294c1491ec4cfe0c6df61d27b3b49f247f70cfe578e1ef03c1ca5b8dba20308ea0521e98729393638197302c74734d335e84c8bda7d6758dc402df0d2494c03f78148a820cb5c4fb2dd1700648487e5ad250eeed8ffb2c3bf0648f40850b127ef8bb46899175304a1b1636c105bdb2e1d0eaa617ad7bbd507540a24fe8b42a6d573e0e2a09bfd557c0e8527f0b19f95690240e872a3169d8f5fadd955a32497256badef3f1b39189c440aed6b5581c8a8172389d624cb5acf6a75af946e7abcd1900ca0ae56472d16e70773218e5ceaf1b07d769f38e356e4ee7c4b9b37f2b3ac03854c32db2f0414979953b9c0be95fe0dd1491c57cc28e047b6b26661081fbe8562ef1f15bcc43988626ac9637ec9cb660b6bf018d4dcfc2ff57b1fc9f600a8c74d2961dfe883d339c49ae65c99fe6915b315aa0a853c51fd86d54b6b89f037b4c67569f89fd4353c25a614fac2c0a21339f653a7a9db6a84013c2cb6c3b9850046960242e28363eca12c031a6026af7499b9cb7a4b2 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0008Part00.hi_sum,
    Row0008Part01.hi_sum,
    Row0008Part02.hi_sum,
    Row0008Part03.hi_sum,
    Row0008Part04.hi_sum,
    Row0008Part05.hi_sum,
    Row0008Part06.hi_sum,
    Row0008Part07.hi_sum,
    Row0008Part08.hi_sum,
    Row0008Part09.hi_sum,
    Row0008Part10.hi_sum,
    Row0008Part11.hi_sum,
    Row0008Part12.hi_sum,
    Row0008Part13.hi_sum,
    Row0008Part14.hi_sum,
    Row0008Part15.hi_sum,
    Row0008Part16.hi_sum,
    Row0008Part17.hi_sum,
    Row0008Part18.hi_sum,
    Row0008Part19.hi_sum,
    Row0008Part20.hi_sum,
    Row0008Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (7 : Fin 1000) = true := by
  have hlo : (rowAt (7 : Fin 1000).val).lo = 0x19ba8fc7f481868411a6acb6db1d769843c6e50fca9ade7d2d4d21addb42950224beca03b915ac9eda2e024c8332b801905adcfc58f15dd7992c294c1491ec4cfe0c6df61d27b3b49f247f70cfe578e1ef03c1ca5b8dba20308ea0521e98729393638197302c74734d335e84c8bda7d6758dc402df0d2494c03f78148a820cb5c4fb2dd1700648487e5ad250eeed8ffb2c3bf0648f40850b127ef8bb46899175304a1b1636c105bdb2e1d0eaa617ad7bbd507540a24fe8b42a6d573e0e2a09bfd557c0e8527f0b19f95690240e872a3169d8f5fadd955a32497256badef3f1b39189c440aed6b5581c8a8172389d624cb5acf6a75af946e7abcd1900ca0ae56472d16e70773218e5ceaf1b07d769f38e356e4ee7c4b9b37f2b3ac03854c32db2f0414979953b9c0be95fe0dd1491c57cc28e047b6b26661081fbe8562ef1f15bcc43988626ac9637ec9cb660b6bf018d4dcfc2ff57b1fc9f600a8c74d2961dfe883d339c49ae65c99fe6915b315aa0a853c51fd86d54b6b89f037b4c67569f89fd4353c25a614fac2c0a21339f653a7a9db6a84013c2cb6c3b9850046960242e28363eca12c031a6026af7499b9cb7a4ad := by decide +kernel
  have hden : bracketDen (focusAt (7 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x19ba8fc7f481868411a6acb6db1d769843c6e50fca9ade7d2d4d21addb42950224beca03b915ac9eda2e024c8332b801905adcfc58f15dd7992c294c1491ec4cfe0c6df61d27b3b49f247f70cfe578e1ef03c1ca5b8dba20308ea0521e98729393638197302c74734d335e84c8bda7d6758dc402df0d2494c03f78148a820cb5c4fb2dd1700648487e5ad250eeed8ffb2c3bf0648f40850b127ef8bb46899175304a1b1636c105bdb2e1d0eaa617ad7bbd507540a24fe8b42a6d573e0e2a09bfd557c0e8527f0b19f95690240e872a3169d8f5fadd955a32497256badef3f1b39189c440aed6b5581c8a8172389d624cb5acf6a75af946e7abcd1900ca0ae56472d16e70773218e5ceaf1b07d769f38e356e4ee7c4b9b37f2b3ac03854c32db2f0414979953b9c0be95fe0dd1491c57cc28e047b6b26661081fbe8562ef1f15bcc43988626ac9637ec9cb660b6bf018d4dcfc2ff57b1fc9f600a8c74d2961dfe883d339c49ae65c99fe6915b315aa0a853c51fd86d54b6b89f037b4c67569f89fd4353c25a614fac2c0a21339f653a7a9db6a84013c2cb6c3b9850046960242e28363eca12c031a6026af7499b9cb7a4ad : ℤ) + 5 = 0x19ba8fc7f481868411a6acb6db1d769843c6e50fca9ade7d2d4d21addb42950224beca03b915ac9eda2e024c8332b801905adcfc58f15dd7992c294c1491ec4cfe0c6df61d27b3b49f247f70cfe578e1ef03c1ca5b8dba20308ea0521e98729393638197302c74734d335e84c8bda7d6758dc402df0d2494c03f78148a820cb5c4fb2dd1700648487e5ad250eeed8ffb2c3bf0648f40850b127ef8bb46899175304a1b1636c105bdb2e1d0eaa617ad7bbd507540a24fe8b42a6d573e0e2a09bfd557c0e8527f0b19f95690240e872a3169d8f5fadd955a32497256badef3f1b39189c440aed6b5581c8a8172389d624cb5acf6a75af946e7abcd1900ca0ae56472d16e70773218e5ceaf1b07d769f38e356e4ee7c4b9b37f2b3ac03854c32db2f0414979953b9c0be95fe0dd1491c57cc28e047b6b26661081fbe8562ef1f15bcc43988626ac9637ec9cb660b6bf018d4dcfc2ff57b1fc9f600a8c74d2961dfe883d339c49ae65c99fe6915b315aa0a853c51fd86d54b6b89f037b4c67569f89fd4353c25a614fac2c0a21339f653a7a9db6a84013c2cb6c3b9850046960242e28363eca12c031a6026af7499b9cb7a4b2 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0008 :
    betaHardy (catalogLo (7 : Fin 1000)) * betaHardy (catalogHi (7 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
