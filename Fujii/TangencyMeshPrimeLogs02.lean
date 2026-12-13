import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_101 : LogOK 101 (-4728669864346115928965251732500795581960098463426) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_103 : LogOK 103 (-4757327677385784083652271083373906669217674883960) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_107 : LogOK 107 (-4813010665036302909486356564872161737058602719972) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_109 : LogOK 109 (-4840076283669929757219789838716626486175909528163) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_113 : LogOK 113 (-4892748709849423723248565563106036868093874050290) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_127 : LogOK 127 (-5063451030899619646978306216354335619046541693879) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_131 : LogOK 131 (-5108772542672890408597318785529658469351921555086) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_137 : LogOK 137 (-5174223851237788515708434258243659497061653221791) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_139 : LogOK 139 (-5195405405140338687818579874846362461866365283477) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_149 : LogOK 149 (-5296939391758384127920752795965632131287143343776) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_151 : LogOK 151 (-5316426368955509637485195604179620546380403799682) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_157 : LogOK 157 (-5373375195767234398722816362863911947709061326607) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs02 : ∀ s ∈ seeds02, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds02, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_101
  · exact log_103
  · exact log_107
  · exact log_109
  · exact log_113
  · exact log_127
  · exact log_131
  · exact log_137
  · exact log_139
  · exact log_149
  · exact log_151
  · exact log_157

end Fujii.Tangency.MeshPrimes
