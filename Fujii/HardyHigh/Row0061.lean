import Fujii.HardyHigh.Row0061Part00
import Fujii.HardyHigh.Row0061Part01
import Fujii.HardyHigh.Row0061Part02
import Fujii.HardyHigh.Row0061Part03
import Fujii.HardyHigh.Row0061Part04
import Fujii.HardyHigh.Row0061Part05
import Fujii.HardyHigh.Row0061Part06
import Fujii.HardyHigh.Row0061Part07
import Fujii.HardyHigh.Row0061Part08
import Fujii.HardyHigh.Row0061Part09
import Fujii.HardyHigh.Row0061Part10
import Fujii.HardyHigh.Row0061Part11
import Fujii.HardyHigh.Row0061Part12
import Fujii.HardyHigh.Row0061Part13
import Fujii.HardyHigh.Row0061Part14
import Fujii.HardyHigh.Row0061Part15
import Fujii.HardyHigh.Row0061Part16
import Fujii.HardyHigh.Row0061Part17
import Fujii.HardyHigh.Row0061Part18
import Fujii.HardyHigh.Row0061Part19
import Fujii.HardyHigh.Row0061Part20
import Fujii.HardyHigh.Row0061Part21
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
  ⟨highNodesPart00, Row0061Part00.lo⟩,
  ⟨highNodesPart01, Row0061Part01.lo⟩,
  ⟨highNodesPart02, Row0061Part02.lo⟩,
  ⟨highNodesPart03, Row0061Part03.lo⟩,
  ⟨highNodesPart04, Row0061Part04.lo⟩,
  ⟨highNodesPart05, Row0061Part05.lo⟩,
  ⟨highNodesPart06, Row0061Part06.lo⟩,
  ⟨highNodesPart07, Row0061Part07.lo⟩,
  ⟨highNodesPart08, Row0061Part08.lo⟩,
  ⟨highNodesPart09, Row0061Part09.lo⟩,
  ⟨highNodesPart10, Row0061Part10.lo⟩,
  ⟨highNodesPart11, Row0061Part11.lo⟩,
  ⟨highNodesPart12, Row0061Part12.lo⟩,
  ⟨highNodesPart13, Row0061Part13.lo⟩,
  ⟨highNodesPart14, Row0061Part14.lo⟩,
  ⟨highNodesPart15, Row0061Part15.lo⟩,
  ⟨highNodesPart16, Row0061Part16.lo⟩,
  ⟨highNodesPart17, Row0061Part17.lo⟩,
  ⟨highNodesPart18, Row0061Part18.lo⟩,
  ⟨highNodesPart19, Row0061Part19.lo⟩,
  ⟨highNodesPart20, Row0061Part20.lo⟩,
  ⟨highNodesPart21, Row0061Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x732472565498cedf540e1eed97bddbcf5d47ffc883ccd4f1ba203e972e5b1770e5f443c94032ecfa7977f4fc1307b9949df6ec837b274d3423c326511f41ebffe19565e4422382bcda7c0aa412c994b584a43bc0d79b5a019c82275190ca66881c3bfe288736936f01296b44b9644b286c63846afa763591a12ce593fbe7bac637cb66c88141a6956377bc71de08fbcd5f649221546df8c2f22f1b91aa0261ecc9b43e0059eecbf6e263a31613c3ad22fe253a36799c22f73ff7993d89f6cc3c0f7a7c801e49d8859550e37d1b91c55e5ed836158119987c818a65538062a918aef10a70eec752b5783e24e1b810aaf6fd8232912181121ab09d1502b03c1631395d6d3c1f044169dca27249842a700cd746501d47058ad8b11e865d26b6bb86d76a6be568e4217871b866a21dfbc533fdacf12751fc24c36c9afe370288d33111ce231cd993b8a6fed210951559c62c799f62a33738b4f3a8186cd6dbba09eb3bd3e1d459f023434806b55877aa7aa7bf0d6d07de5843128184b065c6dd6d3cfa9b9b52815a8cca896f01e2fddbefa7342eb2ca010c1b2f88388040f2db373f73dd5ffa2df5b7c408e644ccf7153c05ad (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0061Part00.lo_sum,
    Row0061Part01.lo_sum,
    Row0061Part02.lo_sum,
    Row0061Part03.lo_sum,
    Row0061Part04.lo_sum,
    Row0061Part05.lo_sum,
    Row0061Part06.lo_sum,
    Row0061Part07.lo_sum,
    Row0061Part08.lo_sum,
    Row0061Part09.lo_sum,
    Row0061Part10.lo_sum,
    Row0061Part11.lo_sum,
    Row0061Part12.lo_sum,
    Row0061Part13.lo_sum,
    Row0061Part14.lo_sum,
    Row0061Part15.lo_sum,
    Row0061Part16.lo_sum,
    Row0061Part17.lo_sum,
    Row0061Part18.lo_sum,
    Row0061Part19.lo_sum,
    Row0061Part20.lo_sum,
    Row0061Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0061Part00.hi⟩,
  ⟨highNodesPart01, Row0061Part01.hi⟩,
  ⟨highNodesPart02, Row0061Part02.hi⟩,
  ⟨highNodesPart03, Row0061Part03.hi⟩,
  ⟨highNodesPart04, Row0061Part04.hi⟩,
  ⟨highNodesPart05, Row0061Part05.hi⟩,
  ⟨highNodesPart06, Row0061Part06.hi⟩,
  ⟨highNodesPart07, Row0061Part07.hi⟩,
  ⟨highNodesPart08, Row0061Part08.hi⟩,
  ⟨highNodesPart09, Row0061Part09.hi⟩,
  ⟨highNodesPart10, Row0061Part10.hi⟩,
  ⟨highNodesPart11, Row0061Part11.hi⟩,
  ⟨highNodesPart12, Row0061Part12.hi⟩,
  ⟨highNodesPart13, Row0061Part13.hi⟩,
  ⟨highNodesPart14, Row0061Part14.hi⟩,
  ⟨highNodesPart15, Row0061Part15.hi⟩,
  ⟨highNodesPart16, Row0061Part16.hi⟩,
  ⟨highNodesPart17, Row0061Part17.hi⟩,
  ⟨highNodesPart18, Row0061Part18.hi⟩,
  ⟨highNodesPart19, Row0061Part19.hi⟩,
  ⟨highNodesPart20, Row0061Part20.hi⟩,
  ⟨highNodesPart21, Row0061Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x732472565498cedf540e1eed97bddbcf5d47ffc883ccd4f1ba203e972e5b1770e5f443c94032ecfa7977f4fc1307b9949df6ec837b274d3423c326511f41ebffe19565e4422382bcda7c0aa412c994b584a43bc0d79b5a019c82275190ca66881c3bfe288736936f01296b44b9644b286c63846afa763591a12ce593fbe7bac637cb66c88141a6956377bc71de08fbcd5f649221546df8c2f22f1b91aa0261ecc9b43e0059eecbf6e263a31613c3ad22fe253a36799c22f73ff7993d89f6cc3c0f7a7c801e49d8859550e37d1b91c55e5ed836158119987c818a65538062a918aef10a70eec752b5783e24e1b810aaf6fd8232912181121ab09d1502b03c1631395d6d3c1f044169dca27249842a700cd746501d47058ad8b11e865d26b6bb86d76a6be568e4217871b866a21dfbc533fdacf12751fc24c36c9afe370288d33111ce231cd993b8a6fed210951559c62c799f62a33738b4f3a8186cd6dbba09eb3bd3e1d459f023434806b55877aa7aa7bf0d6d07de5843128184b065c6dd6d3cfa9b9b52815a8cca896f01e2fddbefa7342eb2ca010c1b2f88388040f2db373f73dd5ffa2df5b7c408e644ccf7153c05b2 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0061Part00.hi_sum,
    Row0061Part01.hi_sum,
    Row0061Part02.hi_sum,
    Row0061Part03.hi_sum,
    Row0061Part04.hi_sum,
    Row0061Part05.hi_sum,
    Row0061Part06.hi_sum,
    Row0061Part07.hi_sum,
    Row0061Part08.hi_sum,
    Row0061Part09.hi_sum,
    Row0061Part10.hi_sum,
    Row0061Part11.hi_sum,
    Row0061Part12.hi_sum,
    Row0061Part13.hi_sum,
    Row0061Part14.hi_sum,
    Row0061Part15.hi_sum,
    Row0061Part16.hi_sum,
    Row0061Part17.hi_sum,
    Row0061Part18.hi_sum,
    Row0061Part19.hi_sum,
    Row0061Part20.hi_sum,
    Row0061Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (60 : Fin 1000) = true := by
  have hlo : (rowAt (60 : Fin 1000).val).lo = 0x732472565498cedf540e1eed97bddbcf5d47ffc883ccd4f1ba203e972e5b1770e5f443c94032ecfa7977f4fc1307b9949df6ec837b274d3423c326511f41ebffe19565e4422382bcda7c0aa412c994b584a43bc0d79b5a019c82275190ca66881c3bfe288736936f01296b44b9644b286c63846afa763591a12ce593fbe7bac637cb66c88141a6956377bc71de08fbcd5f649221546df8c2f22f1b91aa0261ecc9b43e0059eecbf6e263a31613c3ad22fe253a36799c22f73ff7993d89f6cc3c0f7a7c801e49d8859550e37d1b91c55e5ed836158119987c818a65538062a918aef10a70eec752b5783e24e1b810aaf6fd8232912181121ab09d1502b03c1631395d6d3c1f044169dca27249842a700cd746501d47058ad8b11e865d26b6bb86d76a6be568e4217871b866a21dfbc533fdacf12751fc24c36c9afe370288d33111ce231cd993b8a6fed210951559c62c799f62a33738b4f3a8186cd6dbba09eb3bd3e1d459f023434806b55877aa7aa7bf0d6d07de5843128184b065c6dd6d3cfa9b9b52815a8cca896f01e2fddbefa7342eb2ca010c1b2f88388040f2db373f73dd5ffa2df5b7c408e644ccf7153c05ad := by decide +kernel
  have hden : bracketDen (focusAt (60 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x732472565498cedf540e1eed97bddbcf5d47ffc883ccd4f1ba203e972e5b1770e5f443c94032ecfa7977f4fc1307b9949df6ec837b274d3423c326511f41ebffe19565e4422382bcda7c0aa412c994b584a43bc0d79b5a019c82275190ca66881c3bfe288736936f01296b44b9644b286c63846afa763591a12ce593fbe7bac637cb66c88141a6956377bc71de08fbcd5f649221546df8c2f22f1b91aa0261ecc9b43e0059eecbf6e263a31613c3ad22fe253a36799c22f73ff7993d89f6cc3c0f7a7c801e49d8859550e37d1b91c55e5ed836158119987c818a65538062a918aef10a70eec752b5783e24e1b810aaf6fd8232912181121ab09d1502b03c1631395d6d3c1f044169dca27249842a700cd746501d47058ad8b11e865d26b6bb86d76a6be568e4217871b866a21dfbc533fdacf12751fc24c36c9afe370288d33111ce231cd993b8a6fed210951559c62c799f62a33738b4f3a8186cd6dbba09eb3bd3e1d459f023434806b55877aa7aa7bf0d6d07de5843128184b065c6dd6d3cfa9b9b52815a8cca896f01e2fddbefa7342eb2ca010c1b2f88388040f2db373f73dd5ffa2df5b7c408e644ccf7153c05ad : ℤ) + 5 = 0x732472565498cedf540e1eed97bddbcf5d47ffc883ccd4f1ba203e972e5b1770e5f443c94032ecfa7977f4fc1307b9949df6ec837b274d3423c326511f41ebffe19565e4422382bcda7c0aa412c994b584a43bc0d79b5a019c82275190ca66881c3bfe288736936f01296b44b9644b286c63846afa763591a12ce593fbe7bac637cb66c88141a6956377bc71de08fbcd5f649221546df8c2f22f1b91aa0261ecc9b43e0059eecbf6e263a31613c3ad22fe253a36799c22f73ff7993d89f6cc3c0f7a7c801e49d8859550e37d1b91c55e5ed836158119987c818a65538062a918aef10a70eec752b5783e24e1b810aaf6fd8232912181121ab09d1502b03c1631395d6d3c1f044169dca27249842a700cd746501d47058ad8b11e865d26b6bb86d76a6be568e4217871b866a21dfbc533fdacf12751fc24c36c9afe370288d33111ce231cd993b8a6fed210951559c62c799f62a33738b4f3a8186cd6dbba09eb3bd3e1d459f023434806b55877aa7aa7bf0d6d07de5843128184b065c6dd6d3cfa9b9b52815a8cca896f01e2fddbefa7342eb2ca010c1b2f88388040f2db373f73dd5ffa2df5b7c408e644ccf7153c05b2 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0061 :
    betaHardy (catalogLo (60 : Fin 1000)) * betaHardy (catalogHi (60 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
