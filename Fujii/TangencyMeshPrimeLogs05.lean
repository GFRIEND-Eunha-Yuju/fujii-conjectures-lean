import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_293 : LogOK 293 (-6285245240903762846266445981068064976583513421404) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_307 : LogOK 307 (-6353461032346654397482500428236473577628940779456) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_311 : LogOK 311 (-6372380411593434474530464193322541078402634694826) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_313 : LogOK 313 (-6381749043913664570219696256247199309528852658652) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_317 : LogOK 317 (-6400308044252659182857491051469767094411739285246) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_331 : LogOK 331 (-6463469178104468149395982992730886689773959192422) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_337 : LogOK 337 (-6489724404614788398492859287423062244112802728446) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_347 : LogOK 347 (-6532461415675730447310742847397513743998299340392) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_349 : LogOK 349 (-6540860873492216655210353805127734504730432369730) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_353 : LogOK 353 (-6557516343060626150415385697011080028832986872785) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_359 : LogOK 359 (-6582148976224350400827951478887799298922740874987) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_367 : LogOK 367 (-6614359682466373511345100908799108875420445581860) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs05 : ∀ s ∈ seeds05, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds05, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_293
  · exact log_307
  · exact log_311
  · exact log_313
  · exact log_317
  · exact log_331
  · exact log_337
  · exact log_347
  · exact log_349
  · exact log_353
  · exact log_359
  · exact log_367

end Fujii.Tangency.MeshPrimes
