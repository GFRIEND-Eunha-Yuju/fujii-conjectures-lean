import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_229 : LogOK 229 (-5925057277498647857642645284155363760735745433999) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_233 : LogOK 233 (-5950365297543156720238222653831952994421150531676) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_239 : LogOK 239 (-5987524120434087447891683312454754402949339236036) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_241 : LogOK 241 (-5999703371227280036594871252867066892912449605367) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_251 : LogOK 251 (-6059122190039124335866322621162402497180586655407) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_257 : LogOK 257 (-6093647456251292504063867804962600536807938750717) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_263 : LogOK 263 (-6127375913990967921812506731825732860427362900893) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_269 : LogOK 269 (-6160343514185094909440494467665868106234915523087) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_271 : LogOK 271 (-6171169501741122436986631982707523097472717364236) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_277 : LogOK 277 (-6203174466173628976530053156479691370255072161979) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_281 : LogOK 281 (-6224128253586783474466882230712197327768198952284) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_283 : LogOK 283 (-6234493556873430408865992242883866923676473779080) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs04 : ∀ s ∈ seeds04, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds04, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_229
  · exact log_233
  · exact log_239
  · exact log_241
  · exact log_251
  · exact log_257
  · exact log_263
  · exact log_269
  · exact log_271
  · exact log_277
  · exact log_281
  · exact log_283

end Fujii.Tangency.MeshPrimes
