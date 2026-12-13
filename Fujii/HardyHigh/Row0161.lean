import Fujii.HardyHigh.Row0161Part00
import Fujii.HardyHigh.Row0161Part01
import Fujii.HardyHigh.Row0161Part02
import Fujii.HardyHigh.Row0161Part03
import Fujii.HardyHigh.Row0161Part04
import Fujii.HardyHigh.Row0161Part05
import Fujii.HardyHigh.Row0161Part06
import Fujii.HardyHigh.Row0161Part07
import Fujii.HardyHigh.Row0161Part08
import Fujii.HardyHigh.Row0161Part09
import Fujii.HardyHigh.Row0161Part10
import Fujii.HardyHigh.Row0161Part11
import Fujii.HardyHigh.Row0161Part12
import Fujii.HardyHigh.Row0161Part13
import Fujii.HardyHigh.Row0161Part14
import Fujii.HardyHigh.Row0161Part15
import Fujii.HardyHigh.Row0161Part16
import Fujii.HardyHigh.Row0161Part17
import Fujii.HardyHigh.Row0161Part18
import Fujii.HardyHigh.Row0161Part19
import Fujii.HardyHigh.Row0161Part20
import Fujii.HardyHigh.Row0161Part21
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
  ⟨highNodesPart00, Row0161Part00.lo⟩,
  ⟨highNodesPart01, Row0161Part01.lo⟩,
  ⟨highNodesPart02, Row0161Part02.lo⟩,
  ⟨highNodesPart03, Row0161Part03.lo⟩,
  ⟨highNodesPart04, Row0161Part04.lo⟩,
  ⟨highNodesPart05, Row0161Part05.lo⟩,
  ⟨highNodesPart06, Row0161Part06.lo⟩,
  ⟨highNodesPart07, Row0161Part07.lo⟩,
  ⟨highNodesPart08, Row0161Part08.lo⟩,
  ⟨highNodesPart09, Row0161Part09.lo⟩,
  ⟨highNodesPart10, Row0161Part10.lo⟩,
  ⟨highNodesPart11, Row0161Part11.lo⟩,
  ⟨highNodesPart12, Row0161Part12.lo⟩,
  ⟨highNodesPart13, Row0161Part13.lo⟩,
  ⟨highNodesPart14, Row0161Part14.lo⟩,
  ⟨highNodesPart15, Row0161Part15.lo⟩,
  ⟨highNodesPart16, Row0161Part16.lo⟩,
  ⟨highNodesPart17, Row0161Part17.lo⟩,
  ⟨highNodesPart18, Row0161Part18.lo⟩,
  ⟨highNodesPart19, Row0161Part19.lo⟩,
  ⟨highNodesPart20, Row0161Part20.lo⟩,
  ⟨highNodesPart21, Row0161Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf7fec0176880dfa6a1f8a16ceaedf56ae38768d39c2e97277689741a1b30c788d10fe8fd5389530c931e8971fbf25a0f815b68573cb06f163834e1d292d42aa25e0a497834011a5f7e317f6354cf1a6e67fc37f632e15ca25178617127ddf06a07102ce74e4861953d538fcdd931818701225c5fea6557936c0a827f8ff18ddb29418fe5f0e5f710ff7c9df614a4e9bbe9112e345c8e0d07f4205393615238abd4f8b96249ccf460db858c97403334a38ebcc8189e9db87c32f2bbc6bc35ac9c81d1aa89324fd17c7fa4b38d2d01a93a1d079a339ab0832169203900aadeb689434a0ead7d7912743df48b3f65052de6216795a48812ee49d55baeb7d405c00b56569495f4d924b002862ccb8afbea291c3b3650efe20a4b708e95905324203c444eb7c71936c9c6ff5318c5502b3d1b7f4cec605a97e6e045424ef5606d47b3461f3bf92565b73f21f846fe522b32665fa4a2e7e2ff35ba061872660476e8e78f85f76d9df5e73281ac14ac53eab3172199c0dfe3e3374b64551f26ca94f13c85475c4169cf34649cddd922df329e5693dddfefcb3deaa5ae5acf7687539b7daf07729cd7c76fda428eb8fcbfb2352068 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0161Part00.lo_sum,
    Row0161Part01.lo_sum,
    Row0161Part02.lo_sum,
    Row0161Part03.lo_sum,
    Row0161Part04.lo_sum,
    Row0161Part05.lo_sum,
    Row0161Part06.lo_sum,
    Row0161Part07.lo_sum,
    Row0161Part08.lo_sum,
    Row0161Part09.lo_sum,
    Row0161Part10.lo_sum,
    Row0161Part11.lo_sum,
    Row0161Part12.lo_sum,
    Row0161Part13.lo_sum,
    Row0161Part14.lo_sum,
    Row0161Part15.lo_sum,
    Row0161Part16.lo_sum,
    Row0161Part17.lo_sum,
    Row0161Part18.lo_sum,
    Row0161Part19.lo_sum,
    Row0161Part20.lo_sum,
    Row0161Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0161Part00.hi⟩,
  ⟨highNodesPart01, Row0161Part01.hi⟩,
  ⟨highNodesPart02, Row0161Part02.hi⟩,
  ⟨highNodesPart03, Row0161Part03.hi⟩,
  ⟨highNodesPart04, Row0161Part04.hi⟩,
  ⟨highNodesPart05, Row0161Part05.hi⟩,
  ⟨highNodesPart06, Row0161Part06.hi⟩,
  ⟨highNodesPart07, Row0161Part07.hi⟩,
  ⟨highNodesPart08, Row0161Part08.hi⟩,
  ⟨highNodesPart09, Row0161Part09.hi⟩,
  ⟨highNodesPart10, Row0161Part10.hi⟩,
  ⟨highNodesPart11, Row0161Part11.hi⟩,
  ⟨highNodesPart12, Row0161Part12.hi⟩,
  ⟨highNodesPart13, Row0161Part13.hi⟩,
  ⟨highNodesPart14, Row0161Part14.hi⟩,
  ⟨highNodesPart15, Row0161Part15.hi⟩,
  ⟨highNodesPart16, Row0161Part16.hi⟩,
  ⟨highNodesPart17, Row0161Part17.hi⟩,
  ⟨highNodesPart18, Row0161Part18.hi⟩,
  ⟨highNodesPart19, Row0161Part19.hi⟩,
  ⟨highNodesPart20, Row0161Part20.hi⟩,
  ⟨highNodesPart21, Row0161Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf7fec0176880dfa6a1f8a16ceaedf56ae38768d39c2e97277689741a1b30c788d10fe8fd5389530c931e8971fbf25a0f815b68573cb06f163834e1d292d42aa25e0a497834011a5f7e317f6354cf1a6e67fc37f632e15ca25178617127ddf06a07102ce74e4861953d538fcdd931818701225c5fea6557936c0a827f8ff18ddb29418fe5f0e5f710ff7c9df614a4e9bbe9112e345c8e0d07f4205393615238abd4f8b96249ccf460db858c97403334a38ebcc8189e9db87c32f2bbc6bc35ac9c81d1aa89324fd17c7fa4b38d2d01a93a1d079a339ab0832169203900aadeb689434a0ead7d7912743df48b3f65052de6216795a48812ee49d55baeb7d405c00b56569495f4d924b002862ccb8afbea291c3b3650efe20a4b708e95905324203c444eb7c71936c9c6ff5318c5502b3d1b7f4cec605a97e6e045424ef5606d47b3461f3bf92565b73f21f846fe522b32665fa4a2e7e2ff35ba061872660476e8e78f85f76d9df5e73281ac14ac53eab3172199c0dfe3e3374b64551f26ca94f13c85475c4169cf34649cddd922df329e5693dddfefcb3deaa5ae5acf7687539b7daf07729cd7c76fda428eb8fcbfb235206d (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0161Part00.hi_sum,
    Row0161Part01.hi_sum,
    Row0161Part02.hi_sum,
    Row0161Part03.hi_sum,
    Row0161Part04.hi_sum,
    Row0161Part05.hi_sum,
    Row0161Part06.hi_sum,
    Row0161Part07.hi_sum,
    Row0161Part08.hi_sum,
    Row0161Part09.hi_sum,
    Row0161Part10.hi_sum,
    Row0161Part11.hi_sum,
    Row0161Part12.hi_sum,
    Row0161Part13.hi_sum,
    Row0161Part14.hi_sum,
    Row0161Part15.hi_sum,
    Row0161Part16.hi_sum,
    Row0161Part17.hi_sum,
    Row0161Part18.hi_sum,
    Row0161Part19.hi_sum,
    Row0161Part20.hi_sum,
    Row0161Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (160 : Fin 1000) = true := by
  have hlo : (rowAt (160 : Fin 1000).val).lo = 0xf7fec0176880dfa6a1f8a16ceaedf56ae38768d39c2e97277689741a1b30c788d10fe8fd5389530c931e8971fbf25a0f815b68573cb06f163834e1d292d42aa25e0a497834011a5f7e317f6354cf1a6e67fc37f632e15ca25178617127ddf06a07102ce74e4861953d538fcdd931818701225c5fea6557936c0a827f8ff18ddb29418fe5f0e5f710ff7c9df614a4e9bbe9112e345c8e0d07f4205393615238abd4f8b96249ccf460db858c97403334a38ebcc8189e9db87c32f2bbc6bc35ac9c81d1aa89324fd17c7fa4b38d2d01a93a1d079a339ab0832169203900aadeb689434a0ead7d7912743df48b3f65052de6216795a48812ee49d55baeb7d405c00b56569495f4d924b002862ccb8afbea291c3b3650efe20a4b708e95905324203c444eb7c71936c9c6ff5318c5502b3d1b7f4cec605a97e6e045424ef5606d47b3461f3bf92565b73f21f846fe522b32665fa4a2e7e2ff35ba061872660476e8e78f85f76d9df5e73281ac14ac53eab3172199c0dfe3e3374b64551f26ca94f13c85475c4169cf34649cddd922df329e5693dddfefcb3deaa5ae5acf7687539b7daf07729cd7c76fda428eb8fcbfb2352068 := by decide +kernel
  have hden : bracketDen (focusAt (160 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf7fec0176880dfa6a1f8a16ceaedf56ae38768d39c2e97277689741a1b30c788d10fe8fd5389530c931e8971fbf25a0f815b68573cb06f163834e1d292d42aa25e0a497834011a5f7e317f6354cf1a6e67fc37f632e15ca25178617127ddf06a07102ce74e4861953d538fcdd931818701225c5fea6557936c0a827f8ff18ddb29418fe5f0e5f710ff7c9df614a4e9bbe9112e345c8e0d07f4205393615238abd4f8b96249ccf460db858c97403334a38ebcc8189e9db87c32f2bbc6bc35ac9c81d1aa89324fd17c7fa4b38d2d01a93a1d079a339ab0832169203900aadeb689434a0ead7d7912743df48b3f65052de6216795a48812ee49d55baeb7d405c00b56569495f4d924b002862ccb8afbea291c3b3650efe20a4b708e95905324203c444eb7c71936c9c6ff5318c5502b3d1b7f4cec605a97e6e045424ef5606d47b3461f3bf92565b73f21f846fe522b32665fa4a2e7e2ff35ba061872660476e8e78f85f76d9df5e73281ac14ac53eab3172199c0dfe3e3374b64551f26ca94f13c85475c4169cf34649cddd922df329e5693dddfefcb3deaa5ae5acf7687539b7daf07729cd7c76fda428eb8fcbfb2352068 : ℤ) + 5 = 0xf7fec0176880dfa6a1f8a16ceaedf56ae38768d39c2e97277689741a1b30c788d10fe8fd5389530c931e8971fbf25a0f815b68573cb06f163834e1d292d42aa25e0a497834011a5f7e317f6354cf1a6e67fc37f632e15ca25178617127ddf06a07102ce74e4861953d538fcdd931818701225c5fea6557936c0a827f8ff18ddb29418fe5f0e5f710ff7c9df614a4e9bbe9112e345c8e0d07f4205393615238abd4f8b96249ccf460db858c97403334a38ebcc8189e9db87c32f2bbc6bc35ac9c81d1aa89324fd17c7fa4b38d2d01a93a1d079a339ab0832169203900aadeb689434a0ead7d7912743df48b3f65052de6216795a48812ee49d55baeb7d405c00b56569495f4d924b002862ccb8afbea291c3b3650efe20a4b708e95905324203c444eb7c71936c9c6ff5318c5502b3d1b7f4cec605a97e6e045424ef5606d47b3461f3bf92565b73f21f846fe522b32665fa4a2e7e2ff35ba061872660476e8e78f85f76d9df5e73281ac14ac53eab3172199c0dfe3e3374b64551f26ca94f13c85475c4169cf34649cddd922df329e5693dddfefcb3deaa5ae5acf7687539b7daf07729cd7c76fda428eb8fcbfb235206d by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0161 :
    betaHardy (catalogLo (160 : Fin 1000)) * betaHardy (catalogHi (160 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
