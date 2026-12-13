import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_373 : LogOK 373 (-6638060228395949275492124007500819571610006521259) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_379 : LogOK 379 (-6661382557942654209940433943961901608176305803153) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_383 : LogOK 383 (-6676726548092185864061637446098113841614301906826) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_389 : LogOK 389 (-6699444647554282893609203005013780422712035811455) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_397 : LogOK 397 (-6729196344411294576748241465353255995156324734413) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_401 : LogOK 401 (-6743848112609999019342396300962348737005703868866) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_409 : LogOK 409 (-6772718219501393413278865360234987554727915963340) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_419 : LogOK 419 (-6808021907962021639055304986183664028649356753120) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_421 : LogOK 421 (-6814981452719446343634994637138364204822339167203) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_431 : LogOK 431 (-6849290578416036086254458780091985989174124520752) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_433 : LogOK 433 (-6856056801785296806374610308548393235387759596813) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_439 : LogOK 439 (-6876169527051453069137565187128525132557914111466) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs06 : ∀ s ∈ seeds06, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds06, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_373
  · exact log_379
  · exact log_383
  · exact log_389
  · exact log_397
  · exact log_401
  · exact log_409
  · exact log_419
  · exact log_421
  · exact log_431
  · exact log_433
  · exact log_439

end Fujii.Tangency.MeshPrimes
