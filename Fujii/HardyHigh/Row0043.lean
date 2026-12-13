import Fujii.HardyHigh.Row0043Part00
import Fujii.HardyHigh.Row0043Part01
import Fujii.HardyHigh.Row0043Part02
import Fujii.HardyHigh.Row0043Part03
import Fujii.HardyHigh.Row0043Part04
import Fujii.HardyHigh.Row0043Part05
import Fujii.HardyHigh.Row0043Part06
import Fujii.HardyHigh.Row0043Part07
import Fujii.HardyHigh.Row0043Part08
import Fujii.HardyHigh.Row0043Part09
import Fujii.HardyHigh.Row0043Part10
import Fujii.HardyHigh.Row0043Part11
import Fujii.HardyHigh.Row0043Part12
import Fujii.HardyHigh.Row0043Part13
import Fujii.HardyHigh.Row0043Part14
import Fujii.HardyHigh.Row0043Part15
import Fujii.HardyHigh.Row0043Part16
import Fujii.HardyHigh.Row0043Part17
import Fujii.HardyHigh.Row0043Part18
import Fujii.HardyHigh.Row0043Part19
import Fujii.HardyHigh.Row0043Part20
import Fujii.HardyHigh.Row0043Part21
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
  ⟨highNodesPart00, Row0043Part00.lo⟩,
  ⟨highNodesPart01, Row0043Part01.lo⟩,
  ⟨highNodesPart02, Row0043Part02.lo⟩,
  ⟨highNodesPart03, Row0043Part03.lo⟩,
  ⟨highNodesPart04, Row0043Part04.lo⟩,
  ⟨highNodesPart05, Row0043Part05.lo⟩,
  ⟨highNodesPart06, Row0043Part06.lo⟩,
  ⟨highNodesPart07, Row0043Part07.lo⟩,
  ⟨highNodesPart08, Row0043Part08.lo⟩,
  ⟨highNodesPart09, Row0043Part09.lo⟩,
  ⟨highNodesPart10, Row0043Part10.lo⟩,
  ⟨highNodesPart11, Row0043Part11.lo⟩,
  ⟨highNodesPart12, Row0043Part12.lo⟩,
  ⟨highNodesPart13, Row0043Part13.lo⟩,
  ⟨highNodesPart14, Row0043Part14.lo⟩,
  ⟨highNodesPart15, Row0043Part15.lo⟩,
  ⟨highNodesPart16, Row0043Part16.lo⟩,
  ⟨highNodesPart17, Row0043Part17.lo⟩,
  ⟨highNodesPart18, Row0043Part18.lo⟩,
  ⟨highNodesPart19, Row0043Part19.lo⟩,
  ⟨highNodesPart20, Row0043Part20.lo⟩,
  ⟨highNodesPart21, Row0043Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x57a13534e9542227a4af4cf38051ff30e9531c17bc80e3e4c50ab10b8bfef2b195e10ee7dc25fdf1287bdfd556fff11fa036503aa626a3a9083dc90e4484943118b545706624be4e1c953ad030767be13530e2bdd320a7587cba79df46f2fa3fa10b244fa1ed8acf179b43e23bdd589323e6b28173b1dca932dd502302ed5653d6163c21b21e267aa71a498a2bfb0bb00a64cf5c2696820a9526ba759b19d7ee89bec3dc93343923a4474b077e6696b20f29ba2bed0b4f0479eaa673d6ad9d31d41aafd8b7182415954790bb0c6652e60d2f15ae0de43abd63c22132668bac446e1c2dda8cc076b242a75c2781178c20adc2b0475bf1409d29389323ff25e2b69ce97782351dfbd62faf4bce8dbc4485753c2b84d7e293c3adba547b681ac154571d90b833b9cf6785b61e7fe455bcbd96a4d6229039347c213de6cb80b3b39933cbf3288e76d5c90e67b666c3ca96465bd904bef47f34ba4ab882091bce0cac4a3d39e459ee8097752c56fb1f58e6be9b740ac8f56e875df3558f5d792b0592a98ebb602dd7cbaf12da3159d38e6d579c9f5d60818d3a6e2cd588e609c622772deac1544aba6fe0ef8323dd9f5a01686b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0043Part00.lo_sum,
    Row0043Part01.lo_sum,
    Row0043Part02.lo_sum,
    Row0043Part03.lo_sum,
    Row0043Part04.lo_sum,
    Row0043Part05.lo_sum,
    Row0043Part06.lo_sum,
    Row0043Part07.lo_sum,
    Row0043Part08.lo_sum,
    Row0043Part09.lo_sum,
    Row0043Part10.lo_sum,
    Row0043Part11.lo_sum,
    Row0043Part12.lo_sum,
    Row0043Part13.lo_sum,
    Row0043Part14.lo_sum,
    Row0043Part15.lo_sum,
    Row0043Part16.lo_sum,
    Row0043Part17.lo_sum,
    Row0043Part18.lo_sum,
    Row0043Part19.lo_sum,
    Row0043Part20.lo_sum,
    Row0043Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0043Part00.hi⟩,
  ⟨highNodesPart01, Row0043Part01.hi⟩,
  ⟨highNodesPart02, Row0043Part02.hi⟩,
  ⟨highNodesPart03, Row0043Part03.hi⟩,
  ⟨highNodesPart04, Row0043Part04.hi⟩,
  ⟨highNodesPart05, Row0043Part05.hi⟩,
  ⟨highNodesPart06, Row0043Part06.hi⟩,
  ⟨highNodesPart07, Row0043Part07.hi⟩,
  ⟨highNodesPart08, Row0043Part08.hi⟩,
  ⟨highNodesPart09, Row0043Part09.hi⟩,
  ⟨highNodesPart10, Row0043Part10.hi⟩,
  ⟨highNodesPart11, Row0043Part11.hi⟩,
  ⟨highNodesPart12, Row0043Part12.hi⟩,
  ⟨highNodesPart13, Row0043Part13.hi⟩,
  ⟨highNodesPart14, Row0043Part14.hi⟩,
  ⟨highNodesPart15, Row0043Part15.hi⟩,
  ⟨highNodesPart16, Row0043Part16.hi⟩,
  ⟨highNodesPart17, Row0043Part17.hi⟩,
  ⟨highNodesPart18, Row0043Part18.hi⟩,
  ⟨highNodesPart19, Row0043Part19.hi⟩,
  ⟨highNodesPart20, Row0043Part20.hi⟩,
  ⟨highNodesPart21, Row0043Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x57a13534e9542227a4af4cf38051ff30e9531c17bc80e3e4c50ab10b8bfef2b195e10ee7dc25fdf1287bdfd556fff11fa036503aa626a3a9083dc90e4484943118b545706624be4e1c953ad030767be13530e2bdd320a7587cba79df46f2fa3fa10b244fa1ed8acf179b43e23bdd589323e6b28173b1dca932dd502302ed5653d6163c21b21e267aa71a498a2bfb0bb00a64cf5c2696820a9526ba759b19d7ee89bec3dc93343923a4474b077e6696b20f29ba2bed0b4f0479eaa673d6ad9d31d41aafd8b7182415954790bb0c6652e60d2f15ae0de43abd63c22132668bac446e1c2dda8cc076b242a75c2781178c20adc2b0475bf1409d29389323ff25e2b69ce97782351dfbd62faf4bce8dbc4485753c2b84d7e293c3adba547b681ac154571d90b833b9cf6785b61e7fe455bcbd96a4d6229039347c213de6cb80b3b39933cbf3288e76d5c90e67b666c3ca96465bd904bef47f34ba4ab882091bce0cac4a3d39e459ee8097752c56fb1f58e6be9b740ac8f56e875df3558f5d792b0592a98ebb602dd7cbaf12da3159d38e6d579c9f5d60818d3a6e2cd588e609c622772deac1544aba6fe0ef8323dd9f5a016870 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0043Part00.hi_sum,
    Row0043Part01.hi_sum,
    Row0043Part02.hi_sum,
    Row0043Part03.hi_sum,
    Row0043Part04.hi_sum,
    Row0043Part05.hi_sum,
    Row0043Part06.hi_sum,
    Row0043Part07.hi_sum,
    Row0043Part08.hi_sum,
    Row0043Part09.hi_sum,
    Row0043Part10.hi_sum,
    Row0043Part11.hi_sum,
    Row0043Part12.hi_sum,
    Row0043Part13.hi_sum,
    Row0043Part14.hi_sum,
    Row0043Part15.hi_sum,
    Row0043Part16.hi_sum,
    Row0043Part17.hi_sum,
    Row0043Part18.hi_sum,
    Row0043Part19.hi_sum,
    Row0043Part20.hi_sum,
    Row0043Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (42 : Fin 1000) = true := by
  have hlo : (rowAt (42 : Fin 1000).val).lo = 0x57a13534e9542227a4af4cf38051ff30e9531c17bc80e3e4c50ab10b8bfef2b195e10ee7dc25fdf1287bdfd556fff11fa036503aa626a3a9083dc90e4484943118b545706624be4e1c953ad030767be13530e2bdd320a7587cba79df46f2fa3fa10b244fa1ed8acf179b43e23bdd589323e6b28173b1dca932dd502302ed5653d6163c21b21e267aa71a498a2bfb0bb00a64cf5c2696820a9526ba759b19d7ee89bec3dc93343923a4474b077e6696b20f29ba2bed0b4f0479eaa673d6ad9d31d41aafd8b7182415954790bb0c6652e60d2f15ae0de43abd63c22132668bac446e1c2dda8cc076b242a75c2781178c20adc2b0475bf1409d29389323ff25e2b69ce97782351dfbd62faf4bce8dbc4485753c2b84d7e293c3adba547b681ac154571d90b833b9cf6785b61e7fe455bcbd96a4d6229039347c213de6cb80b3b39933cbf3288e76d5c90e67b666c3ca96465bd904bef47f34ba4ab882091bce0cac4a3d39e459ee8097752c56fb1f58e6be9b740ac8f56e875df3558f5d792b0592a98ebb602dd7cbaf12da3159d38e6d579c9f5d60818d3a6e2cd588e609c622772deac1544aba6fe0ef8323dd9f5a01686b := by decide +kernel
  have hden : bracketDen (focusAt (42 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x57a13534e9542227a4af4cf38051ff30e9531c17bc80e3e4c50ab10b8bfef2b195e10ee7dc25fdf1287bdfd556fff11fa036503aa626a3a9083dc90e4484943118b545706624be4e1c953ad030767be13530e2bdd320a7587cba79df46f2fa3fa10b244fa1ed8acf179b43e23bdd589323e6b28173b1dca932dd502302ed5653d6163c21b21e267aa71a498a2bfb0bb00a64cf5c2696820a9526ba759b19d7ee89bec3dc93343923a4474b077e6696b20f29ba2bed0b4f0479eaa673d6ad9d31d41aafd8b7182415954790bb0c6652e60d2f15ae0de43abd63c22132668bac446e1c2dda8cc076b242a75c2781178c20adc2b0475bf1409d29389323ff25e2b69ce97782351dfbd62faf4bce8dbc4485753c2b84d7e293c3adba547b681ac154571d90b833b9cf6785b61e7fe455bcbd96a4d6229039347c213de6cb80b3b39933cbf3288e76d5c90e67b666c3ca96465bd904bef47f34ba4ab882091bce0cac4a3d39e459ee8097752c56fb1f58e6be9b740ac8f56e875df3558f5d792b0592a98ebb602dd7cbaf12da3159d38e6d579c9f5d60818d3a6e2cd588e609c622772deac1544aba6fe0ef8323dd9f5a01686b : ℤ) + 5 = 0x57a13534e9542227a4af4cf38051ff30e9531c17bc80e3e4c50ab10b8bfef2b195e10ee7dc25fdf1287bdfd556fff11fa036503aa626a3a9083dc90e4484943118b545706624be4e1c953ad030767be13530e2bdd320a7587cba79df46f2fa3fa10b244fa1ed8acf179b43e23bdd589323e6b28173b1dca932dd502302ed5653d6163c21b21e267aa71a498a2bfb0bb00a64cf5c2696820a9526ba759b19d7ee89bec3dc93343923a4474b077e6696b20f29ba2bed0b4f0479eaa673d6ad9d31d41aafd8b7182415954790bb0c6652e60d2f15ae0de43abd63c22132668bac446e1c2dda8cc076b242a75c2781178c20adc2b0475bf1409d29389323ff25e2b69ce97782351dfbd62faf4bce8dbc4485753c2b84d7e293c3adba547b681ac154571d90b833b9cf6785b61e7fe455bcbd96a4d6229039347c213de6cb80b3b39933cbf3288e76d5c90e67b666c3ca96465bd904bef47f34ba4ab882091bce0cac4a3d39e459ee8097752c56fb1f58e6be9b740ac8f56e875df3558f5d792b0592a98ebb602dd7cbaf12da3159d38e6d579c9f5d60818d3a6e2cd588e609c622772deac1544aba6fe0ef8323dd9f5a016870 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0043 :
    betaHardy (catalogLo (42 : Fin 1000)) * betaHardy (catalogHi (42 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
