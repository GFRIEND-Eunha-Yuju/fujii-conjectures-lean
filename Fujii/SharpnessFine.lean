import Fujii.SharpnessFineTail
import Fujii.ExponentialThreshold

/-! # A finite certificate interface for the sharpness interval in TeX line 84

The lower endpoint uses an absolute sum over the beta zeros in `window`. The upper
endpoint uses the real part of a sum at one explicit orbit point. Both sums retain
analytic multiplicity through `normalizedPhaseCoefficients`. The companion Arb
verification supplies the two finite inequalities. The infinite tail, normalization,
and conversion of the two strict signs to bounds on `Fujii.alphaStar` are proved here. -/
noncomputable section
open Set Finset
namespace Fujii.SharpnessFine

/-- Sum of coefficient norms over the closed height window, including both signs. -/
def windowAbsolute (a : ℝ) : ℝ := ∑ z ∈ window, ‖normalizedPhaseCoefficients a 1 z‖

/-- The real part of the finite Fourier sum for the specified tuple of phases. -/
def windowPhase (a : ℝ) (u : BetaPhaseSpace) : ℝ :=
  (∑ z ∈ window, normalizedPhaseCoefficients a 1 z * (u z : ℂ)).re

/-- Integer logarithmic scale supplied in the independent certificate's `witness.txt`. -/
def witness : ℤ :=
  -18360810869773297609032738118416972684415069060788719471953601229281563943810723642170876123472463108912877946405561562932479651906099297324022610487347939009713316812671861555412474575762366738832141771575824268491868324410861619976761145823787808592677389153783780911796721740834786838140636339123292528907437743997998814583597272247833726520498417504328567435792357008238141032883233342370024885655662605662500036310565871443159076570503691816150490081394498297254854894190679926545918525903513304163254890467867789003633621195345811594799803512292228294530459699206117549086178164912166837792830913020071040052414704878367897216718254825506191598487964307453350718033169348233825370687141984256933108177224877365196576799652045959588590922164629779127207

lemma windowPhase_le_absolute (a : ℝ) (u : BetaPhaseSpace) : windowPhase a u ≤ windowAbsolute a := by
  unfold windowPhase windowAbsolute
  apply (Complex.re_le_norm _).trans
  simpa only [norm_mul, Circle.norm_coe, mul_one] using
    (norm_sum_le window (fun z ↦ normalizedPhaseCoefficients a 1 z * (u z : ℂ)))

/-- Uniform truncation error, including every orbit point and every common log-scale. -/
theorem phaseSeries_window_error (hRH : RH4) {a : ℝ} (ha : 0 < a) (hu : a ≤ 20.405)
    (u : BetaPhaseSpace) : |phaseSeries (normalizedPhaseCoefficients a 1) u - windowPhase a u| <
      4 / 10^32 := by
  let f (z : StripZero) := normalizedPhaseCoefficients a 1 z * (u z : ℂ)
  have hn : Summable (fun z ↦ ‖f z‖) := by
    simpa only [f, norm_mul, Circle.norm_coe, mul_one] using normalizedPhaseCoefficients_summable hRH ha one_pos
  have hs : Summable f := hn.of_norm
  change |(∑' z, f z).re - (∑ z ∈ window, f z).re| < _
  rw [← hs.sum_add_tsum_compl (s := window), Complex.add_re, add_sub_cancel_left]
  apply (Complex.abs_re_le_norm _).trans_lt
  let W : Set StripZero := (window : Set StripZero)ᶜ
  have hW : Summable (fun z : W ↦ ‖f z.val‖) := hn.subtype _
  apply (norm_tsum_le_tsum_norm hW).trans_lt
  simpa only [f, norm_mul, Circle.norm_coe, mul_one] using tail_lt hRH ha hu

/-- An absolute finite sum gives a strict upper bound for the true peak. -/
theorem peak_lt_windowAbsolute (hRH : RH4) {a : ℝ} (ha : 0 < a) (hu : a ≤ 20.405) :
    normalizedRaceSup a 1 < windowAbsolute a - 1 + 4/10^32 := by
  obtain ⟨u, _, hp, _⟩ := normalizedRaceSup_attained hRH ha one_pos
  have h := (abs_lt.mp (phaseSeries_window_error hRH ha hu u)).2
  rw [phaseSeries_normalizedPhaseCoefficients ha, hp] at h
  linarith only [h, windowPhase_le_absolute a u]

/-- One real log-scale and the absolute tail give a strict lower bound for the true peak. -/
theorem windowOrbit_lt_peak (hRH : RH4) {a : ℝ} (ha : 0 < a) (hu : a ≤ 20.405) (y : ℝ) :
    windowPhase a (betaPhaseOrbit y) - 1 - 4/10^32 < normalizedRaceSup a 1 := by
  have h := (abs_lt.mp (phaseSeries_window_error hRH ha hu (betaPhaseOrbit y))).1
  rw [phaseSeries_normalizedPhaseCoefficients ha, phaseProfile_orbit] at h
  have hpeak : normalizedRaceValue a 1 y ≤ normalizedRaceSup a 1 := by
    simpa only [phaseProfile_orbit] using phaseProfile_le_peak hRH ha one_pos
      ⟨betaPhaseOrbit y, betaPhaseOrbit_mem_group y⟩
  linarith only [h, hpeak]

private lemma peak_at_threshold (hRH : RH4) : normalizedRaceSup alphaStar 1 = 0 :=
  ((normalizedRaceSup_sign_criticalOrder hRH (alphaStar_pos hRH) one_pos).2.1).mpr
    (alphaStar_spec hRH).2.symm

/-- TeX line 84, reduced to the two explicit finite checks in `verify.py`. -/
theorem alphaStar_interval_of_finite_checks (hRH : RH4)
    (hlo : windowAbsolute 20.404423534 < 1 - 4/10^11)
    (hhi : 1 + 1/10^8 < windowPhase 20.404424091 (betaPhaseOrbit (witness : ℝ))) :
    20.404423534 < alphaStar ∧ alphaStar < 20.404424091 := by
  have ha : (0 : ℝ) < 20.404423534 := by norm_num
  have hb : (0 : ℝ) < 20.404424091 := by norm_num
  have hlo' := peak_lt_windowAbsolute hRH ha (by norm_num)
  have hhi' := windowOrbit_lt_peak hRH hb (by norm_num) (witness : ℝ)
  have hmono := peak_strictMono_sharpness hRH one_pos
  have hc := alphaStar_pos hRH
  have hz := peak_at_threshold hRH
  have hneg : normalizedRaceSup 20.404423534 1 < 0 := by
    calc normalizedRaceSup 20.404423534 1 < _ := hlo'
         _ < (1 - 4/10^11) - 1 + 4/10^32 := by gcongr
         _ < 0 := by norm_num
  have hpos : 0 < normalizedRaceSup 20.404424091 1 := by
    calc (0 : ℝ) < (1 + 1/10^8) - 1 - 4/10^32 := by norm_num
         _ < windowPhase 20.404424091 (betaPhaseOrbit (witness : ℝ)) - 1 - 4/10^32 := by gcongr
         _ < _ := hhi'
  constructor
  · apply lt_of_not_ge
    intro h
    have hh : normalizedRaceSup alphaStar 1 ≤ normalizedRaceSup 20.404423534 1 :=
      hmono.monotoneOn hc ha h
    rw [hz] at hh
    exact (not_lt_of_ge hh) hneg
  · apply lt_of_not_ge
    intro h
    have hh : normalizedRaceSup 20.404424091 1 ≤ normalizedRaceSup alphaStar 1 :=
      hmono.monotoneOn hb hc h
    rw [hz] at hh
    exact (not_lt_of_ge hh) hpos

private lemma phaseSeries_le_absolute_sum {w : PhaseCoefficients}
    (hw : Summable (fun z ↦ ‖w z‖)) (u : BetaPhaseSpace) : phaseSeries w u ≤ ∑' z, ‖w z‖ := by
  let f (z : StripZero) := w z * (u z : ℂ)
  have hf : Summable (fun z ↦ ‖f z‖) := by simpa only [f, norm_mul, Circle.norm_coe, mul_one] using hw
  exact (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hf).trans_eq (tsum_congr fun z ↦ by simp [f]))

private lemma phaseSeries_eq_absolute_sum_iff {w : PhaseCoefficients}
    (hw : Summable (fun z ↦ ‖w z‖)) (u : BetaPhaseSpace) :
    phaseSeries w u = ∑' z, ‖w z‖ ↔ ∀ z, (w z * (u z : ℂ)).re = ‖w z‖ := by
  let f (z : StripZero) := w z * (u z : ℂ)
  have hf : Summable (fun z ↦ ‖f z‖) := by simpa only [f, norm_mul, Circle.norm_coe, mul_one] using hw
  have hs : Summable f := hf.of_norm
  have hr : Summable (fun z ↦ (f z).re) := (Complex.reCLM.hasSum hs.hasSum).summable
  have hle (z : StripZero) : (f z).re ≤ ‖w z‖ := by simpa [f] using Complex.re_le_norm (f z)
  change (∑' z, f z).re = ∑' z, ‖w z‖ ↔ ∀ z, (f z).re = ‖w z‖
  rw [Complex.re_tsum hs]
  constructor
  · intro he z
    apply le_antisymm (hle z)
    apply le_of_not_gt
    intro hz
    exact (ne_of_lt (Summable.tsum_lt_tsum (i := z) hle hz hr hw)) he
  · exact fun he ↦ tsum_congr he

/-- The full absolute Gamma sum majorizes the true peak plus its removed constant. -/
theorem peak_add_one_le_absolute_sum (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    normalizedRaceSup a 1 + 1 ≤ ∑' z, ‖normalizedPhaseCoefficients a 1 z‖ := by
  obtain ⟨u, _, hp, _⟩ := normalizedRaceSup_attained hRH ha one_pos
  have h := phaseSeries_le_absolute_sum (normalizedPhaseCoefficients_summable hRH ha one_pos) u
  rwa [phaseSeries_normalizedPhaseCoefficients ha, hp] at h

/-- In particular any positive sharpness at which the absolute sum reaches one is at
or below `alphaStar`. -/
theorem le_alphaStar_of_absolute_sum_le_one (hRH : RH4) {a : ℝ} (ha : 0 < a)
    (h : (∑' z, ‖normalizedPhaseCoefficients a 1 z‖) ≤ 1) : a ≤ alphaStar := by
  have hpeak := (peak_add_one_le_absolute_sum hRH ha).trans h
  apply le_of_not_gt
  intro hgt
  have hh : normalizedRaceSup alphaStar 1 < normalizedRaceSup a 1 :=
    peak_strictMono_sharpness hRH one_pos (alphaStar_pos hRH) ha hgt
  rw [peak_at_threshold hRH] at hh
  linarith only [hh, hpeak]

/-- The equality asked for in §4 holds at the true threshold iff one point in the
closure of the common real orbit aligns every individual coefficient. -/
theorem alphaStar_absolute_eq_one_iff (hRH : RH4) :
    (∑' z, ‖normalizedPhaseCoefficients alphaStar 1 z‖) = 1 ↔
      ∃ u ∈ betaOrbitClosure, ∀ z, (normalizedPhaseCoefficients alphaStar 1 z * (u z : ℂ)).re =
        ‖normalizedPhaseCoefficients alphaStar 1 z‖ := by
  have ha := alphaStar_pos hRH
  have hw := normalizedPhaseCoefficients_summable hRH ha one_pos
  have hzero := peak_at_threshold hRH
  constructor
  · intro habs
    obtain ⟨u, hu, hpeak, _⟩ := normalizedRaceSup_attained hRH ha one_pos
    refine ⟨u, hu, (phaseSeries_eq_absolute_sum_iff hw u).mp ?_⟩
    rw [phaseSeries_normalizedPhaseCoefficients ha, hpeak, hzero, zero_add, habs]
  · rintro ⟨u, hu, halign⟩
    apply le_antisymm
    · rw [← (phaseSeries_eq_absolute_sum_iff hw u).mpr halign, phaseSeries_normalizedPhaseCoefficients ha]
      have hp := phaseProfile_le_peak hRH ha one_pos ⟨u, hu⟩
      change phaseProfile alphaStar 1 u ≤ normalizedRaceSup alphaStar 1 at hp
      rw [hzero] at hp
      linarith only [hp]
    · simpa only [hzero, zero_add] using peak_add_one_le_absolute_sum hRH ha

end Fujii.SharpnessFine
