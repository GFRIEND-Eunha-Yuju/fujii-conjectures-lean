import Fujii.TangencyMeshPrimeLogCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Fujii.Tangency.MeshPrimes

private theorem log_43 : LogOK 43 (-3480663799918495291970087296861915217335583176030) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_47 : LogOK 47 (-3610660696368072026397306798729541303190223325024) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_53 : LogOK 53 (-3786251804841242051212277167887483077588140233208) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_59 : LogOK 59 (-3942991323049446015483098617364267090419121475475) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_61 : LogOK 61 (-3991712555853282525254680308400380179976903661445) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_67 : LogOK 67 (-4128828820216232222597019989825209122746437978757) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_71 : LogOK 71 (-4213577292216546741059242155183353747401965349633) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_73 : LogOK 73 (-4254177170643376670066752750540772828575942690400) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_79 : LogOK 79 (-4369618863115721773039910958513691048920719393400) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_83 : LogOK 83 (-4441806455902182405858845919482052881524195752081) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_89 : LogOK 89 (-4543813076249734824185765760373495429701842729066) := by
  apply logCheck_sound (by decide)
  decide +kernel

private theorem log_97 : LogOK 97 (-4669611257901523342758276266728880374810574173945) := by
  apply logCheck_sound (by decide)
  decide +kernel

theorem logs01 : ∀ s ∈ seeds01, LogOK s.prime s.logNum := by
  intro s hs
  simp only [seeds01, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact log_43
  · exact log_47
  · exact log_53
  · exact log_59
  · exact log_61
  · exact log_67
  · exact log_71
  · exact log_73
  · exact log_79
  · exact log_83
  · exact log_89
  · exact log_97

end Fujii.Tangency.MeshPrimes
