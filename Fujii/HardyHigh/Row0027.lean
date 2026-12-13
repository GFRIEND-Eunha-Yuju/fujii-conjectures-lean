import Fujii.HardyHigh.Row0027Part00
import Fujii.HardyHigh.Row0027Part01
import Fujii.HardyHigh.Row0027Part02
import Fujii.HardyHigh.Row0027Part03
import Fujii.HardyHigh.Row0027Part04
import Fujii.HardyHigh.Row0027Part05
import Fujii.HardyHigh.Row0027Part06
import Fujii.HardyHigh.Row0027Part07
import Fujii.HardyHigh.Row0027Part08
import Fujii.HardyHigh.Row0027Part09
import Fujii.HardyHigh.Row0027Part10
import Fujii.HardyHigh.Row0027Part11
import Fujii.HardyHigh.Row0027Part12
import Fujii.HardyHigh.Row0027Part13
import Fujii.HardyHigh.Row0027Part14
import Fujii.HardyHigh.Row0027Part15
import Fujii.HardyHigh.Row0027Part16
import Fujii.HardyHigh.Row0027Part17
import Fujii.HardyHigh.Row0027Part18
import Fujii.HardyHigh.Row0027Part19
import Fujii.HardyHigh.Row0027Part20
import Fujii.HardyHigh.Row0027Part21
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
  ⟨highNodesPart00, Row0027Part00.lo⟩,
  ⟨highNodesPart01, Row0027Part01.lo⟩,
  ⟨highNodesPart02, Row0027Part02.lo⟩,
  ⟨highNodesPart03, Row0027Part03.lo⟩,
  ⟨highNodesPart04, Row0027Part04.lo⟩,
  ⟨highNodesPart05, Row0027Part05.lo⟩,
  ⟨highNodesPart06, Row0027Part06.lo⟩,
  ⟨highNodesPart07, Row0027Part07.lo⟩,
  ⟨highNodesPart08, Row0027Part08.lo⟩,
  ⟨highNodesPart09, Row0027Part09.lo⟩,
  ⟨highNodesPart10, Row0027Part10.lo⟩,
  ⟨highNodesPart11, Row0027Part11.lo⟩,
  ⟨highNodesPart12, Row0027Part12.lo⟩,
  ⟨highNodesPart13, Row0027Part13.lo⟩,
  ⟨highNodesPart14, Row0027Part14.lo⟩,
  ⟨highNodesPart15, Row0027Part15.lo⟩,
  ⟨highNodesPart16, Row0027Part16.lo⟩,
  ⟨highNodesPart17, Row0027Part17.lo⟩,
  ⟨highNodesPart18, Row0027Part18.lo⟩,
  ⟨highNodesPart19, Row0027Part19.lo⟩,
  ⟨highNodesPart20, Row0027Part20.lo⟩,
  ⟨highNodesPart21, Row0027Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x3e0235b9b90ff2a23c25d87c33a5b90a775aa92f6c17ef20c7980eab01bc45aa1acb6c1b65ff2ce639ea64857761c712d0083e7338021d4f658c2229f59d2d1f8bf47f982ee6a2d264c32617c9f4de2cc186c7ed68b00df1082e298af2ed44646fbdf84ed2e3694405a64b23fac7ad89b175ce32f36afd8a4306c5f04c54d611842992aa27b2e210d1307c878c1e6b94d5a7dab79039ee5a016909a263b6c2997e45a75458b1fe5808ba775a2dfd14ef12c55ae353305bedf349cd867ef3f028418cbe7721c9981b7c66376ed71c2f10fb4377bd5b3374944292639968336963c1b88797df70a6ebe6dd1b9bda93d3c73d24ec510c36c80843ed273937bfea087abf39b9bc0e932c0cdfaa424ba5fb1d6c0fcfd89a3988f8a87b914917a957694d6b04f82b2e8d9a34af4021403fa4822cae7eb1727d1a9c932373b4955eed6f66890ce11c69005c73ea590581babf91607136a67749a561214f742499c5ee8de42e838627a35cfde21948e4a749a853ae5020c105a11249a72cd30b8932e6f371011aa8c03eef791a31f1a1778addbc79672550b43c26da8289ab6eb6d67fc95754f3765ba8bb933dfd8cb655118bbf67 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0027Part00.lo_sum,
    Row0027Part01.lo_sum,
    Row0027Part02.lo_sum,
    Row0027Part03.lo_sum,
    Row0027Part04.lo_sum,
    Row0027Part05.lo_sum,
    Row0027Part06.lo_sum,
    Row0027Part07.lo_sum,
    Row0027Part08.lo_sum,
    Row0027Part09.lo_sum,
    Row0027Part10.lo_sum,
    Row0027Part11.lo_sum,
    Row0027Part12.lo_sum,
    Row0027Part13.lo_sum,
    Row0027Part14.lo_sum,
    Row0027Part15.lo_sum,
    Row0027Part16.lo_sum,
    Row0027Part17.lo_sum,
    Row0027Part18.lo_sum,
    Row0027Part19.lo_sum,
    Row0027Part20.lo_sum,
    Row0027Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0027Part00.hi⟩,
  ⟨highNodesPart01, Row0027Part01.hi⟩,
  ⟨highNodesPart02, Row0027Part02.hi⟩,
  ⟨highNodesPart03, Row0027Part03.hi⟩,
  ⟨highNodesPart04, Row0027Part04.hi⟩,
  ⟨highNodesPart05, Row0027Part05.hi⟩,
  ⟨highNodesPart06, Row0027Part06.hi⟩,
  ⟨highNodesPart07, Row0027Part07.hi⟩,
  ⟨highNodesPart08, Row0027Part08.hi⟩,
  ⟨highNodesPart09, Row0027Part09.hi⟩,
  ⟨highNodesPart10, Row0027Part10.hi⟩,
  ⟨highNodesPart11, Row0027Part11.hi⟩,
  ⟨highNodesPart12, Row0027Part12.hi⟩,
  ⟨highNodesPart13, Row0027Part13.hi⟩,
  ⟨highNodesPart14, Row0027Part14.hi⟩,
  ⟨highNodesPart15, Row0027Part15.hi⟩,
  ⟨highNodesPart16, Row0027Part16.hi⟩,
  ⟨highNodesPart17, Row0027Part17.hi⟩,
  ⟨highNodesPart18, Row0027Part18.hi⟩,
  ⟨highNodesPart19, Row0027Part19.hi⟩,
  ⟨highNodesPart20, Row0027Part20.hi⟩,
  ⟨highNodesPart21, Row0027Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x3e0235b9b90ff2a23c25d87c33a5b90a775aa92f6c17ef20c7980eab01bc45aa1acb6c1b65ff2ce639ea64857761c712d0083e7338021d4f658c2229f59d2d1f8bf47f982ee6a2d264c32617c9f4de2cc186c7ed68b00df1082e298af2ed44646fbdf84ed2e3694405a64b23fac7ad89b175ce32f36afd8a4306c5f04c54d611842992aa27b2e210d1307c878c1e6b94d5a7dab79039ee5a016909a263b6c2997e45a75458b1fe5808ba775a2dfd14ef12c55ae353305bedf349cd867ef3f028418cbe7721c9981b7c66376ed71c2f10fb4377bd5b3374944292639968336963c1b88797df70a6ebe6dd1b9bda93d3c73d24ec510c36c80843ed273937bfea087abf39b9bc0e932c0cdfaa424ba5fb1d6c0fcfd89a3988f8a87b914917a957694d6b04f82b2e8d9a34af4021403fa4822cae7eb1727d1a9c932373b4955eed6f66890ce11c69005c73ea590581babf91607136a67749a561214f742499c5ee8de42e838627a35cfde21948e4a749a853ae5020c105a11249a72cd30b8932e6f371011aa8c03eef791a31f1a1778addbc79672550b43c26da8289ab6eb6d67fc95754f3765ba8bb933dfd8cb655118bbf6c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0027Part00.hi_sum,
    Row0027Part01.hi_sum,
    Row0027Part02.hi_sum,
    Row0027Part03.hi_sum,
    Row0027Part04.hi_sum,
    Row0027Part05.hi_sum,
    Row0027Part06.hi_sum,
    Row0027Part07.hi_sum,
    Row0027Part08.hi_sum,
    Row0027Part09.hi_sum,
    Row0027Part10.hi_sum,
    Row0027Part11.hi_sum,
    Row0027Part12.hi_sum,
    Row0027Part13.hi_sum,
    Row0027Part14.hi_sum,
    Row0027Part15.hi_sum,
    Row0027Part16.hi_sum,
    Row0027Part17.hi_sum,
    Row0027Part18.hi_sum,
    Row0027Part19.hi_sum,
    Row0027Part20.hi_sum,
    Row0027Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (26 : Fin 1000) = true := by
  have hlo : (rowAt (26 : Fin 1000).val).lo = 0x3e0235b9b90ff2a23c25d87c33a5b90a775aa92f6c17ef20c7980eab01bc45aa1acb6c1b65ff2ce639ea64857761c712d0083e7338021d4f658c2229f59d2d1f8bf47f982ee6a2d264c32617c9f4de2cc186c7ed68b00df1082e298af2ed44646fbdf84ed2e3694405a64b23fac7ad89b175ce32f36afd8a4306c5f04c54d611842992aa27b2e210d1307c878c1e6b94d5a7dab79039ee5a016909a263b6c2997e45a75458b1fe5808ba775a2dfd14ef12c55ae353305bedf349cd867ef3f028418cbe7721c9981b7c66376ed71c2f10fb4377bd5b3374944292639968336963c1b88797df70a6ebe6dd1b9bda93d3c73d24ec510c36c80843ed273937bfea087abf39b9bc0e932c0cdfaa424ba5fb1d6c0fcfd89a3988f8a87b914917a957694d6b04f82b2e8d9a34af4021403fa4822cae7eb1727d1a9c932373b4955eed6f66890ce11c69005c73ea590581babf91607136a67749a561214f742499c5ee8de42e838627a35cfde21948e4a749a853ae5020c105a11249a72cd30b8932e6f371011aa8c03eef791a31f1a1778addbc79672550b43c26da8289ab6eb6d67fc95754f3765ba8bb933dfd8cb655118bbf67 := by decide +kernel
  have hden : bracketDen (focusAt (26 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x3e0235b9b90ff2a23c25d87c33a5b90a775aa92f6c17ef20c7980eab01bc45aa1acb6c1b65ff2ce639ea64857761c712d0083e7338021d4f658c2229f59d2d1f8bf47f982ee6a2d264c32617c9f4de2cc186c7ed68b00df1082e298af2ed44646fbdf84ed2e3694405a64b23fac7ad89b175ce32f36afd8a4306c5f04c54d611842992aa27b2e210d1307c878c1e6b94d5a7dab79039ee5a016909a263b6c2997e45a75458b1fe5808ba775a2dfd14ef12c55ae353305bedf349cd867ef3f028418cbe7721c9981b7c66376ed71c2f10fb4377bd5b3374944292639968336963c1b88797df70a6ebe6dd1b9bda93d3c73d24ec510c36c80843ed273937bfea087abf39b9bc0e932c0cdfaa424ba5fb1d6c0fcfd89a3988f8a87b914917a957694d6b04f82b2e8d9a34af4021403fa4822cae7eb1727d1a9c932373b4955eed6f66890ce11c69005c73ea590581babf91607136a67749a561214f742499c5ee8de42e838627a35cfde21948e4a749a853ae5020c105a11249a72cd30b8932e6f371011aa8c03eef791a31f1a1778addbc79672550b43c26da8289ab6eb6d67fc95754f3765ba8bb933dfd8cb655118bbf67 : ℤ) + 5 = 0x3e0235b9b90ff2a23c25d87c33a5b90a775aa92f6c17ef20c7980eab01bc45aa1acb6c1b65ff2ce639ea64857761c712d0083e7338021d4f658c2229f59d2d1f8bf47f982ee6a2d264c32617c9f4de2cc186c7ed68b00df1082e298af2ed44646fbdf84ed2e3694405a64b23fac7ad89b175ce32f36afd8a4306c5f04c54d611842992aa27b2e210d1307c878c1e6b94d5a7dab79039ee5a016909a263b6c2997e45a75458b1fe5808ba775a2dfd14ef12c55ae353305bedf349cd867ef3f028418cbe7721c9981b7c66376ed71c2f10fb4377bd5b3374944292639968336963c1b88797df70a6ebe6dd1b9bda93d3c73d24ec510c36c80843ed273937bfea087abf39b9bc0e932c0cdfaa424ba5fb1d6c0fcfd89a3988f8a87b914917a957694d6b04f82b2e8d9a34af4021403fa4822cae7eb1727d1a9c932373b4955eed6f66890ce11c69005c73ea590581babf91607136a67749a561214f742499c5ee8de42e838627a35cfde21948e4a749a853ae5020c105a11249a72cd30b8932e6f371011aa8c03eef791a31f1a1778addbc79672550b43c26da8289ab6eb6d67fc95754f3765ba8bb933dfd8cb655118bbf6c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0027 :
    betaHardy (catalogLo (26 : Fin 1000)) * betaHardy (catalogHi (26 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
