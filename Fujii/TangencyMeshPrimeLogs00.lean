import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_3 : LogOK 3 (410712668816534798563773859113150402264220731194) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_5 : LogOK 5 (-335859816708040379465217298018712112742749808301) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_7 : LogOK 7 (-827614541446334071315727913703425102564591600720) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_11 : LogOK 11 (-1488191539846022989866716827228062788453725905951) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_13 : LogOK 13 (-1732341358104055657178301597375183053599657170594) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_17 : LogOK 17 (-2124409613749094910224044577980410787725831147449) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_19 : LogOK 19 (-2286966061575857403916884465731015541155225318876) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_23 : LogOK 23 (-2566193602925200260665647365590083974507516350548) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_29 : LogOK 29 (-2904972041405925820655761740720381718040512452025) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_31 : LogOK 31 (-3002441594431583693119930858534716363277778833904) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_37 : LogOK 37 (-3261026114100192624199123351706516294274262666428) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_41 : LogOK 41 (-3411055328337823209607097922685967422545628350978) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs00 : ∀ s ∈ seeds00, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds00, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_3
  · exact log_5
  · exact log_7
  · exact log_11
  · exact log_13
  · exact log_17
  · exact log_19
  · exact log_23
  · exact log_29
  · exact log_31
  · exact log_37
  · exact log_41

end Fujii.Tangency.MeshPrimes
