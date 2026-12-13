import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_163 : LogOK 163 (-5428187931136871003425206707848137175659782705789) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_167 : LogOK 167 (-5463620009199689928837146877477191975027726067690) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_173 : LogOK 173 (-5515207775505255676253086004713357378449015317103) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_179 : LogOK 179 (-5565036521206521014702672921641883270871940349714) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_181 : LogOK 181 (-5581275595358014674552931176489624126938588742466) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_191 : LogOK 191 (-5659869887302916201519408932519647464486367024883) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_193 : LogOK 193 (-5675094000352941337915962067814969812003396134096) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_197 : LogOK 197 (-5705074572406474003521652639581585454685236449817) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_199 : LogOK 199 (-5719837340729586048800726464328685439417749965178) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_211 : LogOK 211 (-5805413097341153483498882749229178673451245849248) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_223 : LogOK 223 (-5886254069821574689837620869355826932353180599724) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_227 : LogOK 227 (-5912237005490552743953767286591569551926636083884) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs03 : ∀ s ∈ seeds03, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds03, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_163
  · exact log_167
  · exact log_173
  · exact log_179
  · exact log_181
  · exact log_191
  · exact log_193
  · exact log_197
  · exact log_199
  · exact log_211
  · exact log_223
  · exact log_227

end Fujii.Tangency.MeshPrimes
