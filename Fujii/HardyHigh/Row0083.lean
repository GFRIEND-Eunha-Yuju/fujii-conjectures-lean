import Fujii.HardyHigh.Row0083Part00
import Fujii.HardyHigh.Row0083Part01
import Fujii.HardyHigh.Row0083Part02
import Fujii.HardyHigh.Row0083Part03
import Fujii.HardyHigh.Row0083Part04
import Fujii.HardyHigh.Row0083Part05
import Fujii.HardyHigh.Row0083Part06
import Fujii.HardyHigh.Row0083Part07
import Fujii.HardyHigh.Row0083Part08
import Fujii.HardyHigh.Row0083Part09
import Fujii.HardyHigh.Row0083Part10
import Fujii.HardyHigh.Row0083Part11
import Fujii.HardyHigh.Row0083Part12
import Fujii.HardyHigh.Row0083Part13
import Fujii.HardyHigh.Row0083Part14
import Fujii.HardyHigh.Row0083Part15
import Fujii.HardyHigh.Row0083Part16
import Fujii.HardyHigh.Row0083Part17
import Fujii.HardyHigh.Row0083Part18
import Fujii.HardyHigh.Row0083Part19
import Fujii.HardyHigh.Row0083Part20
import Fujii.HardyHigh.Row0083Part21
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
  ⟨highNodesPart00, Row0083Part00.lo⟩,
  ⟨highNodesPart01, Row0083Part01.lo⟩,
  ⟨highNodesPart02, Row0083Part02.lo⟩,
  ⟨highNodesPart03, Row0083Part03.lo⟩,
  ⟨highNodesPart04, Row0083Part04.lo⟩,
  ⟨highNodesPart05, Row0083Part05.lo⟩,
  ⟨highNodesPart06, Row0083Part06.lo⟩,
  ⟨highNodesPart07, Row0083Part07.lo⟩,
  ⟨highNodesPart08, Row0083Part08.lo⟩,
  ⟨highNodesPart09, Row0083Part09.lo⟩,
  ⟨highNodesPart10, Row0083Part10.lo⟩,
  ⟨highNodesPart11, Row0083Part11.lo⟩,
  ⟨highNodesPart12, Row0083Part12.lo⟩,
  ⟨highNodesPart13, Row0083Part13.lo⟩,
  ⟨highNodesPart14, Row0083Part14.lo⟩,
  ⟨highNodesPart15, Row0083Part15.lo⟩,
  ⟨highNodesPart16, Row0083Part16.lo⟩,
  ⟨highNodesPart17, Row0083Part17.lo⟩,
  ⟨highNodesPart18, Row0083Part18.lo⟩,
  ⟨highNodesPart19, Row0083Part19.lo⟩,
  ⟨highNodesPart20, Row0083Part20.lo⟩,
  ⟨highNodesPart21, Row0083Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x9285a2236b053ded2962848402dbe2b82073a5c6fbd21ff44ca6ab5db59dd83b2efcb04e13890b304f2bde4ba582b20bfe4f371d8650b68c30956cb63715027003a7d993a1202532864573b7ea189bf720e5ae7b07b29d9652d731b0bd10004068127921e6ad74f6fe1a1eb5b848a5cea4c373822b3a14b90ca36e50dfa6abadf7965c74571a8aa4b3131ab09093520ab658a7239ba0faa4afcd3517afa971b4349e16a31cc39ee4c5cf7d9d180f695a42e3d7b543feceb4bbb53384c17432486025b3d0bf771b76ca39c54c4732264565f94192474711c439ba4dccaf6c8995e753017a4df3c17c2544e89b41b40f3b5d706c9d59b6fdb9e36845a284ae453980a0295add2d04ffc1fc3149dca553883743eaa1edd35a841cb337a9b3519d6183d58b08446cf8014fc12629dfb14c47aa7f9fdf398c2f37e31bb6b5ab08ccca0567ef887de3050c7d3cb17fcd08f362e65928ae678ff5bff82a96faca445e8158f733b7a968935bd2e5c1a301b7fd0ecb5437eb712274bde6d3983ee3d81bcf5e3024be41cb931c5b1ca7c72df88f464bb64fa6e48690b063534d8b613eed25ee93423d2220efb10926655f435736c71e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0083Part00.lo_sum,
    Row0083Part01.lo_sum,
    Row0083Part02.lo_sum,
    Row0083Part03.lo_sum,
    Row0083Part04.lo_sum,
    Row0083Part05.lo_sum,
    Row0083Part06.lo_sum,
    Row0083Part07.lo_sum,
    Row0083Part08.lo_sum,
    Row0083Part09.lo_sum,
    Row0083Part10.lo_sum,
    Row0083Part11.lo_sum,
    Row0083Part12.lo_sum,
    Row0083Part13.lo_sum,
    Row0083Part14.lo_sum,
    Row0083Part15.lo_sum,
    Row0083Part16.lo_sum,
    Row0083Part17.lo_sum,
    Row0083Part18.lo_sum,
    Row0083Part19.lo_sum,
    Row0083Part20.lo_sum,
    Row0083Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0083Part00.hi⟩,
  ⟨highNodesPart01, Row0083Part01.hi⟩,
  ⟨highNodesPart02, Row0083Part02.hi⟩,
  ⟨highNodesPart03, Row0083Part03.hi⟩,
  ⟨highNodesPart04, Row0083Part04.hi⟩,
  ⟨highNodesPart05, Row0083Part05.hi⟩,
  ⟨highNodesPart06, Row0083Part06.hi⟩,
  ⟨highNodesPart07, Row0083Part07.hi⟩,
  ⟨highNodesPart08, Row0083Part08.hi⟩,
  ⟨highNodesPart09, Row0083Part09.hi⟩,
  ⟨highNodesPart10, Row0083Part10.hi⟩,
  ⟨highNodesPart11, Row0083Part11.hi⟩,
  ⟨highNodesPart12, Row0083Part12.hi⟩,
  ⟨highNodesPart13, Row0083Part13.hi⟩,
  ⟨highNodesPart14, Row0083Part14.hi⟩,
  ⟨highNodesPart15, Row0083Part15.hi⟩,
  ⟨highNodesPart16, Row0083Part16.hi⟩,
  ⟨highNodesPart17, Row0083Part17.hi⟩,
  ⟨highNodesPart18, Row0083Part18.hi⟩,
  ⟨highNodesPart19, Row0083Part19.hi⟩,
  ⟨highNodesPart20, Row0083Part20.hi⟩,
  ⟨highNodesPart21, Row0083Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x9285a2236b053ded2962848402dbe2b82073a5c6fbd21ff44ca6ab5db59dd83b2efcb04e13890b304f2bde4ba582b20bfe4f371d8650b68c30956cb63715027003a7d993a1202532864573b7ea189bf720e5ae7b07b29d9652d731b0bd10004068127921e6ad74f6fe1a1eb5b848a5cea4c373822b3a14b90ca36e50dfa6abadf7965c74571a8aa4b3131ab09093520ab658a7239ba0faa4afcd3517afa971b4349e16a31cc39ee4c5cf7d9d180f695a42e3d7b543feceb4bbb53384c17432486025b3d0bf771b76ca39c54c4732264565f94192474711c439ba4dccaf6c8995e753017a4df3c17c2544e89b41b40f3b5d706c9d59b6fdb9e36845a284ae453980a0295add2d04ffc1fc3149dca553883743eaa1edd35a841cb337a9b3519d6183d58b08446cf8014fc12629dfb14c47aa7f9fdf398c2f37e31bb6b5ab08ccca0567ef887de3050c7d3cb17fcd08f362e65928ae678ff5bff82a96faca445e8158f733b7a968935bd2e5c1a301b7fd0ecb5437eb712274bde6d3983ee3d81bcf5e3024be41cb931c5b1ca7c72df88f464bb64fa6e48690b063534d8b613eed25ee93423d2220efb10926655f435736c723 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0083Part00.hi_sum,
    Row0083Part01.hi_sum,
    Row0083Part02.hi_sum,
    Row0083Part03.hi_sum,
    Row0083Part04.hi_sum,
    Row0083Part05.hi_sum,
    Row0083Part06.hi_sum,
    Row0083Part07.hi_sum,
    Row0083Part08.hi_sum,
    Row0083Part09.hi_sum,
    Row0083Part10.hi_sum,
    Row0083Part11.hi_sum,
    Row0083Part12.hi_sum,
    Row0083Part13.hi_sum,
    Row0083Part14.hi_sum,
    Row0083Part15.hi_sum,
    Row0083Part16.hi_sum,
    Row0083Part17.hi_sum,
    Row0083Part18.hi_sum,
    Row0083Part19.hi_sum,
    Row0083Part20.hi_sum,
    Row0083Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (82 : Fin 1000) = true := by
  have hlo : (rowAt (82 : Fin 1000).val).lo = 0x9285a2236b053ded2962848402dbe2b82073a5c6fbd21ff44ca6ab5db59dd83b2efcb04e13890b304f2bde4ba582b20bfe4f371d8650b68c30956cb63715027003a7d993a1202532864573b7ea189bf720e5ae7b07b29d9652d731b0bd10004068127921e6ad74f6fe1a1eb5b848a5cea4c373822b3a14b90ca36e50dfa6abadf7965c74571a8aa4b3131ab09093520ab658a7239ba0faa4afcd3517afa971b4349e16a31cc39ee4c5cf7d9d180f695a42e3d7b543feceb4bbb53384c17432486025b3d0bf771b76ca39c54c4732264565f94192474711c439ba4dccaf6c8995e753017a4df3c17c2544e89b41b40f3b5d706c9d59b6fdb9e36845a284ae453980a0295add2d04ffc1fc3149dca553883743eaa1edd35a841cb337a9b3519d6183d58b08446cf8014fc12629dfb14c47aa7f9fdf398c2f37e31bb6b5ab08ccca0567ef887de3050c7d3cb17fcd08f362e65928ae678ff5bff82a96faca445e8158f733b7a968935bd2e5c1a301b7fd0ecb5437eb712274bde6d3983ee3d81bcf5e3024be41cb931c5b1ca7c72df88f464bb64fa6e48690b063534d8b613eed25ee93423d2220efb10926655f435736c71e := by decide +kernel
  have hden : bracketDen (focusAt (82 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x9285a2236b053ded2962848402dbe2b82073a5c6fbd21ff44ca6ab5db59dd83b2efcb04e13890b304f2bde4ba582b20bfe4f371d8650b68c30956cb63715027003a7d993a1202532864573b7ea189bf720e5ae7b07b29d9652d731b0bd10004068127921e6ad74f6fe1a1eb5b848a5cea4c373822b3a14b90ca36e50dfa6abadf7965c74571a8aa4b3131ab09093520ab658a7239ba0faa4afcd3517afa971b4349e16a31cc39ee4c5cf7d9d180f695a42e3d7b543feceb4bbb53384c17432486025b3d0bf771b76ca39c54c4732264565f94192474711c439ba4dccaf6c8995e753017a4df3c17c2544e89b41b40f3b5d706c9d59b6fdb9e36845a284ae453980a0295add2d04ffc1fc3149dca553883743eaa1edd35a841cb337a9b3519d6183d58b08446cf8014fc12629dfb14c47aa7f9fdf398c2f37e31bb6b5ab08ccca0567ef887de3050c7d3cb17fcd08f362e65928ae678ff5bff82a96faca445e8158f733b7a968935bd2e5c1a301b7fd0ecb5437eb712274bde6d3983ee3d81bcf5e3024be41cb931c5b1ca7c72df88f464bb64fa6e48690b063534d8b613eed25ee93423d2220efb10926655f435736c71e : ℤ) + 5 = 0x9285a2236b053ded2962848402dbe2b82073a5c6fbd21ff44ca6ab5db59dd83b2efcb04e13890b304f2bde4ba582b20bfe4f371d8650b68c30956cb63715027003a7d993a1202532864573b7ea189bf720e5ae7b07b29d9652d731b0bd10004068127921e6ad74f6fe1a1eb5b848a5cea4c373822b3a14b90ca36e50dfa6abadf7965c74571a8aa4b3131ab09093520ab658a7239ba0faa4afcd3517afa971b4349e16a31cc39ee4c5cf7d9d180f695a42e3d7b543feceb4bbb53384c17432486025b3d0bf771b76ca39c54c4732264565f94192474711c439ba4dccaf6c8995e753017a4df3c17c2544e89b41b40f3b5d706c9d59b6fdb9e36845a284ae453980a0295add2d04ffc1fc3149dca553883743eaa1edd35a841cb337a9b3519d6183d58b08446cf8014fc12629dfb14c47aa7f9fdf398c2f37e31bb6b5ab08ccca0567ef887de3050c7d3cb17fcd08f362e65928ae678ff5bff82a96faca445e8158f733b7a968935bd2e5c1a301b7fd0ecb5437eb712274bde6d3983ee3d81bcf5e3024be41cb931c5b1ca7c72df88f464bb64fa6e48690b063534d8b613eed25ee93423d2220efb10926655f435736c723 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0083 :
    betaHardy (catalogLo (82 : Fin 1000)) * betaHardy (catalogHi (82 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
