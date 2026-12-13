import Fujii.HardyHigh.Row0128Part00
import Fujii.HardyHigh.Row0128Part01
import Fujii.HardyHigh.Row0128Part02
import Fujii.HardyHigh.Row0128Part03
import Fujii.HardyHigh.Row0128Part04
import Fujii.HardyHigh.Row0128Part05
import Fujii.HardyHigh.Row0128Part06
import Fujii.HardyHigh.Row0128Part07
import Fujii.HardyHigh.Row0128Part08
import Fujii.HardyHigh.Row0128Part09
import Fujii.HardyHigh.Row0128Part10
import Fujii.HardyHigh.Row0128Part11
import Fujii.HardyHigh.Row0128Part12
import Fujii.HardyHigh.Row0128Part13
import Fujii.HardyHigh.Row0128Part14
import Fujii.HardyHigh.Row0128Part15
import Fujii.HardyHigh.Row0128Part16
import Fujii.HardyHigh.Row0128Part17
import Fujii.HardyHigh.Row0128Part18
import Fujii.HardyHigh.Row0128Part19
import Fujii.HardyHigh.Row0128Part20
import Fujii.HardyHigh.Row0128Part21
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
  ⟨highNodesPart00, Row0128Part00.lo⟩,
  ⟨highNodesPart01, Row0128Part01.lo⟩,
  ⟨highNodesPart02, Row0128Part02.lo⟩,
  ⟨highNodesPart03, Row0128Part03.lo⟩,
  ⟨highNodesPart04, Row0128Part04.lo⟩,
  ⟨highNodesPart05, Row0128Part05.lo⟩,
  ⟨highNodesPart06, Row0128Part06.lo⟩,
  ⟨highNodesPart07, Row0128Part07.lo⟩,
  ⟨highNodesPart08, Row0128Part08.lo⟩,
  ⟨highNodesPart09, Row0128Part09.lo⟩,
  ⟨highNodesPart10, Row0128Part10.lo⟩,
  ⟨highNodesPart11, Row0128Part11.lo⟩,
  ⟨highNodesPart12, Row0128Part12.lo⟩,
  ⟨highNodesPart13, Row0128Part13.lo⟩,
  ⟨highNodesPart14, Row0128Part14.lo⟩,
  ⟨highNodesPart15, Row0128Part15.lo⟩,
  ⟨highNodesPart16, Row0128Part16.lo⟩,
  ⟨highNodesPart17, Row0128Part17.lo⟩,
  ⟨highNodesPart18, Row0128Part18.lo⟩,
  ⟨highNodesPart19, Row0128Part19.lo⟩,
  ⟨highNodesPart20, Row0128Part20.lo⟩,
  ⟨highNodesPart21, Row0128Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xce6973009e59f4a06de88f40c6edb052166c6321ccedcad10fdf7ea497dff5259649c92e924d8f39d1d58b0085bca2c2f98704159fb2b844fc9406ecd84a97d2229c0057e7ce7fa8ec52f9e932b94869ad76e83f7df5fd30276332a6dab12c7a73245848d69a080e996d52ddb99bcf309e682b9ed82f1a309b946a852ab3a734beb8951f78bc5ec63436a648b7bf43ada6c245e078e59e8c2d7aa3982cd7f356af2153e7ff3ccc648a69bced470f8730c9945fc5aee841c8cb30da0ac21b4bbaa0fad57613e3ef2699ea7f7208d69f45d58b5d23b8b345387ce6f624f6a8f210121af779a00928f44c2961974fbd9def58aceddf25f146f33a9d993ea1b9049e93eca90c551e6de8c06f04039ffc533f138c59efd22165688517a4da3a222ef58296a4877726136a228d9f2ea2acb3d288dbe45ef5a29d8f1b7690a28724d5da7d06e221a7afd1f409b7d1744c3d9475a0f23d4ab1e5dfde2696fd2d3170329ae27b902e2e6aea018dbe6804764f028ab980a328cfba6695897bcd277ee520b38a3d6c7353766254ab9ee0986664103983534b0f53d1ccd75c770fd34ac4031f12c711eb9f0807a29b4b4abf56ffa5d872 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0128Part00.lo_sum,
    Row0128Part01.lo_sum,
    Row0128Part02.lo_sum,
    Row0128Part03.lo_sum,
    Row0128Part04.lo_sum,
    Row0128Part05.lo_sum,
    Row0128Part06.lo_sum,
    Row0128Part07.lo_sum,
    Row0128Part08.lo_sum,
    Row0128Part09.lo_sum,
    Row0128Part10.lo_sum,
    Row0128Part11.lo_sum,
    Row0128Part12.lo_sum,
    Row0128Part13.lo_sum,
    Row0128Part14.lo_sum,
    Row0128Part15.lo_sum,
    Row0128Part16.lo_sum,
    Row0128Part17.lo_sum,
    Row0128Part18.lo_sum,
    Row0128Part19.lo_sum,
    Row0128Part20.lo_sum,
    Row0128Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0128Part00.hi⟩,
  ⟨highNodesPart01, Row0128Part01.hi⟩,
  ⟨highNodesPart02, Row0128Part02.hi⟩,
  ⟨highNodesPart03, Row0128Part03.hi⟩,
  ⟨highNodesPart04, Row0128Part04.hi⟩,
  ⟨highNodesPart05, Row0128Part05.hi⟩,
  ⟨highNodesPart06, Row0128Part06.hi⟩,
  ⟨highNodesPart07, Row0128Part07.hi⟩,
  ⟨highNodesPart08, Row0128Part08.hi⟩,
  ⟨highNodesPart09, Row0128Part09.hi⟩,
  ⟨highNodesPart10, Row0128Part10.hi⟩,
  ⟨highNodesPart11, Row0128Part11.hi⟩,
  ⟨highNodesPart12, Row0128Part12.hi⟩,
  ⟨highNodesPart13, Row0128Part13.hi⟩,
  ⟨highNodesPart14, Row0128Part14.hi⟩,
  ⟨highNodesPart15, Row0128Part15.hi⟩,
  ⟨highNodesPart16, Row0128Part16.hi⟩,
  ⟨highNodesPart17, Row0128Part17.hi⟩,
  ⟨highNodesPart18, Row0128Part18.hi⟩,
  ⟨highNodesPart19, Row0128Part19.hi⟩,
  ⟨highNodesPart20, Row0128Part20.hi⟩,
  ⟨highNodesPart21, Row0128Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xce6973009e59f4a06de88f40c6edb052166c6321ccedcad10fdf7ea497dff5259649c92e924d8f39d1d58b0085bca2c2f98704159fb2b844fc9406ecd84a97d2229c0057e7ce7fa8ec52f9e932b94869ad76e83f7df5fd30276332a6dab12c7a73245848d69a080e996d52ddb99bcf309e682b9ed82f1a309b946a852ab3a734beb8951f78bc5ec63436a648b7bf43ada6c245e078e59e8c2d7aa3982cd7f356af2153e7ff3ccc648a69bced470f8730c9945fc5aee841c8cb30da0ac21b4bbaa0fad57613e3ef2699ea7f7208d69f45d58b5d23b8b345387ce6f624f6a8f210121af779a00928f44c2961974fbd9def58aceddf25f146f33a9d993ea1b9049e93eca90c551e6de8c06f04039ffc533f138c59efd22165688517a4da3a222ef58296a4877726136a228d9f2ea2acb3d288dbe45ef5a29d8f1b7690a28724d5da7d06e221a7afd1f409b7d1744c3d9475a0f23d4ab1e5dfde2696fd2d3170329ae27b902e2e6aea018dbe6804764f028ab980a328cfba6695897bcd277ee520b38a3d6c7353766254ab9ee0986664103983534b0f53d1ccd75c770fd34ac4031f12c711eb9f0807a29b4b4abf56ffa5d877 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0128Part00.hi_sum,
    Row0128Part01.hi_sum,
    Row0128Part02.hi_sum,
    Row0128Part03.hi_sum,
    Row0128Part04.hi_sum,
    Row0128Part05.hi_sum,
    Row0128Part06.hi_sum,
    Row0128Part07.hi_sum,
    Row0128Part08.hi_sum,
    Row0128Part09.hi_sum,
    Row0128Part10.hi_sum,
    Row0128Part11.hi_sum,
    Row0128Part12.hi_sum,
    Row0128Part13.hi_sum,
    Row0128Part14.hi_sum,
    Row0128Part15.hi_sum,
    Row0128Part16.hi_sum,
    Row0128Part17.hi_sum,
    Row0128Part18.hi_sum,
    Row0128Part19.hi_sum,
    Row0128Part20.hi_sum,
    Row0128Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (127 : Fin 1000) = true := by
  have hlo : (rowAt (127 : Fin 1000).val).lo = 0xce6973009e59f4a06de88f40c6edb052166c6321ccedcad10fdf7ea497dff5259649c92e924d8f39d1d58b0085bca2c2f98704159fb2b844fc9406ecd84a97d2229c0057e7ce7fa8ec52f9e932b94869ad76e83f7df5fd30276332a6dab12c7a73245848d69a080e996d52ddb99bcf309e682b9ed82f1a309b946a852ab3a734beb8951f78bc5ec63436a648b7bf43ada6c245e078e59e8c2d7aa3982cd7f356af2153e7ff3ccc648a69bced470f8730c9945fc5aee841c8cb30da0ac21b4bbaa0fad57613e3ef2699ea7f7208d69f45d58b5d23b8b345387ce6f624f6a8f210121af779a00928f44c2961974fbd9def58aceddf25f146f33a9d993ea1b9049e93eca90c551e6de8c06f04039ffc533f138c59efd22165688517a4da3a222ef58296a4877726136a228d9f2ea2acb3d288dbe45ef5a29d8f1b7690a28724d5da7d06e221a7afd1f409b7d1744c3d9475a0f23d4ab1e5dfde2696fd2d3170329ae27b902e2e6aea018dbe6804764f028ab980a328cfba6695897bcd277ee520b38a3d6c7353766254ab9ee0986664103983534b0f53d1ccd75c770fd34ac4031f12c711eb9f0807a29b4b4abf56ffa5d872 := by decide +kernel
  have hden : bracketDen (focusAt (127 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xce6973009e59f4a06de88f40c6edb052166c6321ccedcad10fdf7ea497dff5259649c92e924d8f39d1d58b0085bca2c2f98704159fb2b844fc9406ecd84a97d2229c0057e7ce7fa8ec52f9e932b94869ad76e83f7df5fd30276332a6dab12c7a73245848d69a080e996d52ddb99bcf309e682b9ed82f1a309b946a852ab3a734beb8951f78bc5ec63436a648b7bf43ada6c245e078e59e8c2d7aa3982cd7f356af2153e7ff3ccc648a69bced470f8730c9945fc5aee841c8cb30da0ac21b4bbaa0fad57613e3ef2699ea7f7208d69f45d58b5d23b8b345387ce6f624f6a8f210121af779a00928f44c2961974fbd9def58aceddf25f146f33a9d993ea1b9049e93eca90c551e6de8c06f04039ffc533f138c59efd22165688517a4da3a222ef58296a4877726136a228d9f2ea2acb3d288dbe45ef5a29d8f1b7690a28724d5da7d06e221a7afd1f409b7d1744c3d9475a0f23d4ab1e5dfde2696fd2d3170329ae27b902e2e6aea018dbe6804764f028ab980a328cfba6695897bcd277ee520b38a3d6c7353766254ab9ee0986664103983534b0f53d1ccd75c770fd34ac4031f12c711eb9f0807a29b4b4abf56ffa5d872 : ℤ) + 5 = 0xce6973009e59f4a06de88f40c6edb052166c6321ccedcad10fdf7ea497dff5259649c92e924d8f39d1d58b0085bca2c2f98704159fb2b844fc9406ecd84a97d2229c0057e7ce7fa8ec52f9e932b94869ad76e83f7df5fd30276332a6dab12c7a73245848d69a080e996d52ddb99bcf309e682b9ed82f1a309b946a852ab3a734beb8951f78bc5ec63436a648b7bf43ada6c245e078e59e8c2d7aa3982cd7f356af2153e7ff3ccc648a69bced470f8730c9945fc5aee841c8cb30da0ac21b4bbaa0fad57613e3ef2699ea7f7208d69f45d58b5d23b8b345387ce6f624f6a8f210121af779a00928f44c2961974fbd9def58aceddf25f146f33a9d993ea1b9049e93eca90c551e6de8c06f04039ffc533f138c59efd22165688517a4da3a222ef58296a4877726136a228d9f2ea2acb3d288dbe45ef5a29d8f1b7690a28724d5da7d06e221a7afd1f409b7d1744c3d9475a0f23d4ab1e5dfde2696fd2d3170329ae27b902e2e6aea018dbe6804764f028ab980a328cfba6695897bcd277ee520b38a3d6c7353766254ab9ee0986664103983534b0f53d1ccd75c770fd34ac4031f12c711eb9f0807a29b4b4abf56ffa5d877 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0128 :
    betaHardy (catalogLo (127 : Fin 1000)) * betaHardy (catalogHi (127 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
