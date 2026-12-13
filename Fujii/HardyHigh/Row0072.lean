import Fujii.HardyHigh.Row0072Part00
import Fujii.HardyHigh.Row0072Part01
import Fujii.HardyHigh.Row0072Part02
import Fujii.HardyHigh.Row0072Part03
import Fujii.HardyHigh.Row0072Part04
import Fujii.HardyHigh.Row0072Part05
import Fujii.HardyHigh.Row0072Part06
import Fujii.HardyHigh.Row0072Part07
import Fujii.HardyHigh.Row0072Part08
import Fujii.HardyHigh.Row0072Part09
import Fujii.HardyHigh.Row0072Part10
import Fujii.HardyHigh.Row0072Part11
import Fujii.HardyHigh.Row0072Part12
import Fujii.HardyHigh.Row0072Part13
import Fujii.HardyHigh.Row0072Part14
import Fujii.HardyHigh.Row0072Part15
import Fujii.HardyHigh.Row0072Part16
import Fujii.HardyHigh.Row0072Part17
import Fujii.HardyHigh.Row0072Part18
import Fujii.HardyHigh.Row0072Part19
import Fujii.HardyHigh.Row0072Part20
import Fujii.HardyHigh.Row0072Part21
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
  ⟨highNodesPart00, Row0072Part00.lo⟩,
  ⟨highNodesPart01, Row0072Part01.lo⟩,
  ⟨highNodesPart02, Row0072Part02.lo⟩,
  ⟨highNodesPart03, Row0072Part03.lo⟩,
  ⟨highNodesPart04, Row0072Part04.lo⟩,
  ⟨highNodesPart05, Row0072Part05.lo⟩,
  ⟨highNodesPart06, Row0072Part06.lo⟩,
  ⟨highNodesPart07, Row0072Part07.lo⟩,
  ⟨highNodesPart08, Row0072Part08.lo⟩,
  ⟨highNodesPart09, Row0072Part09.lo⟩,
  ⟨highNodesPart10, Row0072Part10.lo⟩,
  ⟨highNodesPart11, Row0072Part11.lo⟩,
  ⟨highNodesPart12, Row0072Part12.lo⟩,
  ⟨highNodesPart13, Row0072Part13.lo⟩,
  ⟨highNodesPart14, Row0072Part14.lo⟩,
  ⟨highNodesPart15, Row0072Part15.lo⟩,
  ⟨highNodesPart16, Row0072Part16.lo⟩,
  ⟨highNodesPart17, Row0072Part17.lo⟩,
  ⟨highNodesPart18, Row0072Part18.lo⟩,
  ⟨highNodesPart19, Row0072Part19.lo⟩,
  ⟨highNodesPart20, Row0072Part20.lo⟩,
  ⟨highNodesPart21, Row0072Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x8317f4c6f8642500152b1cbab3d12fd3ce27f3f13f56893a077d523346bc35bd858adca8a03f07a962d27266599809c5c51bdbd8d6bf988f244b857162f6beb904327d1acacd207683e60849a5c54fb787d8303b9064e9413aa088db2c4bac6b219eecded98b66f0a7fe173625f87a723bf6c44320e1dec9f3cff8856c94a3bb0fceb2fc061cad38a7936670327533eab5ac6ea7c0b4768c20442f505b5b5a21ecb79e1f577ab28635aa97a0e1892d1854bcc20b20d05135268825d094cb0f171aa3da9f3132c2c2af4f4d1f42ba244f18fd67d27aa8ddaa89bf48c9f5c769e135012552b40cb4de43032ef6b746e1bc4e6835d1e506aee145940ad8e3e6a73b31c18f444c60bfba1445751b4b988944dab353201e7dc8de644972e2ac1f0561f84a511a8a5cf66694a0d3c95ff54d87fb72f5b850162dd265974c791246fe17dee2ae1798df05b534c5131795dbed2a0a30d2e37b7d24a238699722fed3df383a21d72993fec315883ddd8b175a1be6ef4f3a03b24e3014cc233d90a06a8b9319826f8dc63ba6b3864afca80cc2a2680584a521d1c4ddfaf626005e6e1dff3c2e9d288b51888d29f7867c68139bffae32 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0072Part00.lo_sum,
    Row0072Part01.lo_sum,
    Row0072Part02.lo_sum,
    Row0072Part03.lo_sum,
    Row0072Part04.lo_sum,
    Row0072Part05.lo_sum,
    Row0072Part06.lo_sum,
    Row0072Part07.lo_sum,
    Row0072Part08.lo_sum,
    Row0072Part09.lo_sum,
    Row0072Part10.lo_sum,
    Row0072Part11.lo_sum,
    Row0072Part12.lo_sum,
    Row0072Part13.lo_sum,
    Row0072Part14.lo_sum,
    Row0072Part15.lo_sum,
    Row0072Part16.lo_sum,
    Row0072Part17.lo_sum,
    Row0072Part18.lo_sum,
    Row0072Part19.lo_sum,
    Row0072Part20.lo_sum,
    Row0072Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0072Part00.hi⟩,
  ⟨highNodesPart01, Row0072Part01.hi⟩,
  ⟨highNodesPart02, Row0072Part02.hi⟩,
  ⟨highNodesPart03, Row0072Part03.hi⟩,
  ⟨highNodesPart04, Row0072Part04.hi⟩,
  ⟨highNodesPart05, Row0072Part05.hi⟩,
  ⟨highNodesPart06, Row0072Part06.hi⟩,
  ⟨highNodesPart07, Row0072Part07.hi⟩,
  ⟨highNodesPart08, Row0072Part08.hi⟩,
  ⟨highNodesPart09, Row0072Part09.hi⟩,
  ⟨highNodesPart10, Row0072Part10.hi⟩,
  ⟨highNodesPart11, Row0072Part11.hi⟩,
  ⟨highNodesPart12, Row0072Part12.hi⟩,
  ⟨highNodesPart13, Row0072Part13.hi⟩,
  ⟨highNodesPart14, Row0072Part14.hi⟩,
  ⟨highNodesPart15, Row0072Part15.hi⟩,
  ⟨highNodesPart16, Row0072Part16.hi⟩,
  ⟨highNodesPart17, Row0072Part17.hi⟩,
  ⟨highNodesPart18, Row0072Part18.hi⟩,
  ⟨highNodesPart19, Row0072Part19.hi⟩,
  ⟨highNodesPart20, Row0072Part20.hi⟩,
  ⟨highNodesPart21, Row0072Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x8317f4c6f8642500152b1cbab3d12fd3ce27f3f13f56893a077d523346bc35bd858adca8a03f07a962d27266599809c5c51bdbd8d6bf988f244b857162f6beb904327d1acacd207683e60849a5c54fb787d8303b9064e9413aa088db2c4bac6b219eecded98b66f0a7fe173625f87a723bf6c44320e1dec9f3cff8856c94a3bb0fceb2fc061cad38a7936670327533eab5ac6ea7c0b4768c20442f505b5b5a21ecb79e1f577ab28635aa97a0e1892d1854bcc20b20d05135268825d094cb0f171aa3da9f3132c2c2af4f4d1f42ba244f18fd67d27aa8ddaa89bf48c9f5c769e135012552b40cb4de43032ef6b746e1bc4e6835d1e506aee145940ad8e3e6a73b31c18f444c60bfba1445751b4b988944dab353201e7dc8de644972e2ac1f0561f84a511a8a5cf66694a0d3c95ff54d87fb72f5b850162dd265974c791246fe17dee2ae1798df05b534c5131795dbed2a0a30d2e37b7d24a238699722fed3df383a21d72993fec315883ddd8b175a1be6ef4f3a03b24e3014cc233d90a06a8b9319826f8dc63ba6b3864afca80cc2a2680584a521d1c4ddfaf626005e6e1dff3c2e9d288b51888d29f7867c68139bffae37 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0072Part00.hi_sum,
    Row0072Part01.hi_sum,
    Row0072Part02.hi_sum,
    Row0072Part03.hi_sum,
    Row0072Part04.hi_sum,
    Row0072Part05.hi_sum,
    Row0072Part06.hi_sum,
    Row0072Part07.hi_sum,
    Row0072Part08.hi_sum,
    Row0072Part09.hi_sum,
    Row0072Part10.hi_sum,
    Row0072Part11.hi_sum,
    Row0072Part12.hi_sum,
    Row0072Part13.hi_sum,
    Row0072Part14.hi_sum,
    Row0072Part15.hi_sum,
    Row0072Part16.hi_sum,
    Row0072Part17.hi_sum,
    Row0072Part18.hi_sum,
    Row0072Part19.hi_sum,
    Row0072Part20.hi_sum,
    Row0072Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (71 : Fin 1000) = true := by
  have hlo : (rowAt (71 : Fin 1000).val).lo = 0x8317f4c6f8642500152b1cbab3d12fd3ce27f3f13f56893a077d523346bc35bd858adca8a03f07a962d27266599809c5c51bdbd8d6bf988f244b857162f6beb904327d1acacd207683e60849a5c54fb787d8303b9064e9413aa088db2c4bac6b219eecded98b66f0a7fe173625f87a723bf6c44320e1dec9f3cff8856c94a3bb0fceb2fc061cad38a7936670327533eab5ac6ea7c0b4768c20442f505b5b5a21ecb79e1f577ab28635aa97a0e1892d1854bcc20b20d05135268825d094cb0f171aa3da9f3132c2c2af4f4d1f42ba244f18fd67d27aa8ddaa89bf48c9f5c769e135012552b40cb4de43032ef6b746e1bc4e6835d1e506aee145940ad8e3e6a73b31c18f444c60bfba1445751b4b988944dab353201e7dc8de644972e2ac1f0561f84a511a8a5cf66694a0d3c95ff54d87fb72f5b850162dd265974c791246fe17dee2ae1798df05b534c5131795dbed2a0a30d2e37b7d24a238699722fed3df383a21d72993fec315883ddd8b175a1be6ef4f3a03b24e3014cc233d90a06a8b9319826f8dc63ba6b3864afca80cc2a2680584a521d1c4ddfaf626005e6e1dff3c2e9d288b51888d29f7867c68139bffae32 := by decide +kernel
  have hden : bracketDen (focusAt (71 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x8317f4c6f8642500152b1cbab3d12fd3ce27f3f13f56893a077d523346bc35bd858adca8a03f07a962d27266599809c5c51bdbd8d6bf988f244b857162f6beb904327d1acacd207683e60849a5c54fb787d8303b9064e9413aa088db2c4bac6b219eecded98b66f0a7fe173625f87a723bf6c44320e1dec9f3cff8856c94a3bb0fceb2fc061cad38a7936670327533eab5ac6ea7c0b4768c20442f505b5b5a21ecb79e1f577ab28635aa97a0e1892d1854bcc20b20d05135268825d094cb0f171aa3da9f3132c2c2af4f4d1f42ba244f18fd67d27aa8ddaa89bf48c9f5c769e135012552b40cb4de43032ef6b746e1bc4e6835d1e506aee145940ad8e3e6a73b31c18f444c60bfba1445751b4b988944dab353201e7dc8de644972e2ac1f0561f84a511a8a5cf66694a0d3c95ff54d87fb72f5b850162dd265974c791246fe17dee2ae1798df05b534c5131795dbed2a0a30d2e37b7d24a238699722fed3df383a21d72993fec315883ddd8b175a1be6ef4f3a03b24e3014cc233d90a06a8b9319826f8dc63ba6b3864afca80cc2a2680584a521d1c4ddfaf626005e6e1dff3c2e9d288b51888d29f7867c68139bffae32 : ℤ) + 5 = 0x8317f4c6f8642500152b1cbab3d12fd3ce27f3f13f56893a077d523346bc35bd858adca8a03f07a962d27266599809c5c51bdbd8d6bf988f244b857162f6beb904327d1acacd207683e60849a5c54fb787d8303b9064e9413aa088db2c4bac6b219eecded98b66f0a7fe173625f87a723bf6c44320e1dec9f3cff8856c94a3bb0fceb2fc061cad38a7936670327533eab5ac6ea7c0b4768c20442f505b5b5a21ecb79e1f577ab28635aa97a0e1892d1854bcc20b20d05135268825d094cb0f171aa3da9f3132c2c2af4f4d1f42ba244f18fd67d27aa8ddaa89bf48c9f5c769e135012552b40cb4de43032ef6b746e1bc4e6835d1e506aee145940ad8e3e6a73b31c18f444c60bfba1445751b4b988944dab353201e7dc8de644972e2ac1f0561f84a511a8a5cf66694a0d3c95ff54d87fb72f5b850162dd265974c791246fe17dee2ae1798df05b534c5131795dbed2a0a30d2e37b7d24a238699722fed3df383a21d72993fec315883ddd8b175a1be6ef4f3a03b24e3014cc233d90a06a8b9319826f8dc63ba6b3864afca80cc2a2680584a521d1c4ddfaf626005e6e1dff3c2e9d288b51888d29f7867c68139bffae37 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0072 :
    betaHardy (catalogLo (71 : Fin 1000)) * betaHardy (catalogHi (71 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
