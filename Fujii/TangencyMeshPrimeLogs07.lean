import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_443 : LogOK 443 (-6889425868614231643607235190183788453909782182020) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_449 : LogOK 449 (-6909087622155775904222710388571384688126708208762) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_457 : LogOK 457 (-6934898476428438994276190091322632225168888856149) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_461 : LogOK 461 (-6947634954744929831519526981885865851376964246558) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_463 : LogOK 463 (-6953961811540382757239520433577191610582074417485) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_467 : LogOK 467 (-6966533946161098837860438919666758613066991516785) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_479 : LogOK 479 (-7003614200735336641225765359145483236389308492002) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_487 : LogOK 487 (-7027821820624461447766251686644435537106456205656) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_491 : LogOK 491 (-7039776910904322795295303919842864304746971000235) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_499 : LogOK 499 (-7063397653535965086756198254921936034502328415719) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_503 : LogOK 503 (-7075066391268461069161064123093625198887837453422) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_509 : LogOK 509 (-7092396653271499643560022870440855350467171445982) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs07 : ∀ s ∈ seeds07, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds07, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_443
  · exact log_449
  · exact log_457
  · exact log_461
  · exact log_463
  · exact log_467
  · exact log_479
  · exact log_487
  · exact log_491
  · exact log_499
  · exact log_503
  · exact log_509

end Fujii.Tangency.MeshPrimes
