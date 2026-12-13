import Fujii.LargeOrderConsequences
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.Compact

/-! Parameter continuity and the compact maximum in Lemma 3.2. The phase orbit is
indexed by the actual beta zeros, with their multiplicities in the series. Taking the
closure of this orbit retains all relations between ordinates. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Complex
open scoped Topology
namespace Fujii

abbrev BetaPhaseSpace := StripZero → Circle

def betaPhaseOrbit (y : ℝ) : BetaPhaseSpace := fun ρ ↦ Circle.exp (ρ.val.im * y)

def betaOrbitClosure : Set BetaPhaseSpace := closure (range betaPhaseOrbit)

lemma isCompact_betaOrbitClosure : IsCompact betaOrbitClosure := isClosed_closure.isCompact

lemma betaOrbitClosure_nonempty : betaOrbitClosure.Nonempty :=
  (range_nonempty betaPhaseOrbit).mono subset_closure

/-- The paper's real normalized profile on the critical line. -/
def normalizedRaceValue (a r y : ℝ) : ℝ :=
  2 * spectralRaceValue a r y / (mellinSymbol a r (1/2)).re

def normalizedRaceSup (a r : ℝ) : ℝ := sSup (range (normalizedRaceValue a r))

/-- Extension of the critical-line profile to the zero phases. -/
def phaseWave (a r : ℝ) (u : BetaPhaseSpace) : ℂ :=
  ∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * mellinSymbol a r (vertical (1/2) ρ.val.im) * (u ρ : ℂ)

def phaseProfile (a r : ℝ) (u : BetaPhaseSpace) : ℝ :=
  2 * (-mellinSymbol a r (1/2) / 2 - phaseWave a r u).re / (mellinSymbol a r (1/2)).re

@[simp] lemma phaseWave_orbit (a r y : ℝ) : phaseWave a r (betaPhaseOrbit y) = zeroWave a r (1/2) y := by
  unfold phaseWave zeroWave
  apply tsum_congr; intro ρ
  rw [betaPhaseOrbit, Circle.coe_exp, Complex.ofReal_mul]
  congr 2 <;> ring

@[simp] lemma phaseProfile_orbit (a r y : ℝ) :
    phaseProfile a r (betaPhaseOrbit y) = normalizedRaceValue a r y := by
  simp only [phaseProfile, normalizedRaceValue, spectralRaceValue, phaseWave_orbit]

lemma continuousAt_mellinSymbol_params {p : ℝ × ℝ} (ha : 0 < p.1) {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt (fun q : ℝ × ℝ ↦ mellinSymbol q.1 q.2 s) p := by
  have hpos : s / (p.1 : ℂ) ∈ rightHalfPlane := by change 0 < (s / (p.1 : ℂ)).re; simpa using div_pos hs ha
  have harg : ContinuousAt (fun q : ℝ × ℝ ↦ s / (q.1 : ℂ)) p := by fun_prop (disch := exact_mod_cast ha.ne')
  have hlog := (continuousOn_logGamma.continuousAt (isOpen_rightHalfPlane.mem_nhds hpos)).comp (f := fun q : ℝ × ℝ ↦ s / (q.1 : ℂ)) harg
  have hloga : ContinuousAt (fun q : ℝ × ℝ ↦ (Real.log q.1 : ℂ)) p := by fun_prop (disch := exact ha.ne')
  have hrc : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p := by fun_prop
  exact (hrc.mul (hlog.sub hloga)).cexp

abbrev PositiveRaceParameters := (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))

/-- Joint continuity in the parameters and in the zero phases. -/
lemma continuous_phaseWave (hRH : RH4) :
    Continuous fun x : PositiveRaceParameters × BetaPhaseSpace ↦ phaseWave x.1.val.1 x.1.val.2 x.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := x.1.val.1
  let r := x.1.val.2
  have ha : 0 < a := x.1.property.1
  have hr : 0 < r := x.1.property.2
  have hc : (0 : ℝ) < 1/2 := by norm_num
  have hp : Continuous (fun v : PositiveRaceParameters × BetaPhaseSpace ↦ v.1.val) := continuous_subtype_val.comp continuous_fst
  have hca := (continuous_fst.comp hp).tendsto x
  have hcr := (continuous_snd.comp hp).tendsto x
  obtain ⟨C, hC, hbound⟩ := mellinSymbol_polyBound_box (a₁ := a+1) (r₁ := r+1) (b := 1/2)
    (half_pos ha) (half_pos hr) hc 3
  let term (v : PositiveRaceParameters × BetaPhaseSpace) (ρ : StripZero) := (zeroMultiplicity ρ : ℂ) *
    mellinSymbol v.1.val.1 v.1.val.2 (vertical (1/2) ρ.val.im) * (v.2 ρ : ℂ)
  apply tendsto_tsum_of_dominated_convergence (f := term) (g := term x) ((betaZero_weight_summable hRH).mul_left C)
  · intro ρ
    have hM := (continuousAt_mellinSymbol_params ha (s := vertical (1/2) ρ.val.im) (by simp)).comp (f := fun v : PositiveRaceParameters × BetaPhaseSpace ↦ v.1.val) hp.continuousAt
    have hu : Continuous fun v : PositiveRaceParameters × BetaPhaseSpace ↦ (v.2 ρ : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply ρ).comp continuous_snd)
    exact ((continuousAt_const.mul hM).mul hu.continuousAt).tendsto
  · filter_upwards [hca.eventually_const_lt (show a/2 < a by linarith), hca.eventually_lt_const (show a < a+1 by linarith),
      hcr.eventually_const_lt (show r/2 < r by linarith), hcr.eventually_lt_const (show r < r+1 by linarith)] with v ha₀ ha₁ hr₀ hr₁ ρ
    simp only [term, norm_mul, Complex.norm_natCast, Circle.norm_coe, mul_one]
    exact (mul_le_mul_of_nonneg_left (hbound v.1.val.1 ⟨ha₀.le,ha₁.le⟩ v.1.val.2 ⟨hr₀.le,hr₁.le⟩ _ ⟨le_rfl,le_rfl⟩ ρ.val.im)
      (Nat.cast_nonneg _)).trans_eq (by ring)

private lemma continuous_phaseProfile (hRH : RH4) :
    Continuous fun x : PositiveRaceParameters × BetaPhaseSpace ↦ phaseProfile x.1.val.1 x.1.val.2 x.2 := by
  rw [continuous_iff_continuousAt]; intro x
  have hM := (continuousAt_mellinSymbol_params x.1.property.1 (s := 1/2) (by norm_num)).comp (f := fun v : PositiveRaceParameters × BetaPhaseSpace ↦ v.1.val)
    (continuous_subtype_val.comp (continuous_fst (X := PositiveRaceParameters) (Y := BetaPhaseSpace))).continuousAt
  have hden : 0 < (mellinSymbol x.1.val.1 x.1.val.2 (1/2)).re := by
    simpa using symbol_axis_re_pos x.1.property.1 (σ := 1/2) (by norm_num) x.1.val.2
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    ((hM.neg.div_const 2).sub (continuous_phaseWave hRH).continuousAt))).div
    (Complex.continuous_re.continuousAt.comp hM) hden.ne'

lemma continuous_phaseProfile_at_params (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Continuous (phaseProfile a r) := by
  let p : PositiveRaceParameters := ⟨(a,r),ha,hr⟩
  let embed (u : BetaPhaseSpace) : PositiveRaceParameters × BetaPhaseSpace := (p,u)
  have he : Continuous embed := Continuous.prodMk_right (Y := BetaPhaseSpace) p
  change Continuous ((fun x : PositiveRaceParameters × BetaPhaseSpace ↦
    phaseProfile x.1.val.1 x.1.val.2 x.2) ∘ embed)
  exact (continuous_phaseProfile hRH).comp he

/-- Maximization on the compact orbit closure preserves the supremum over real log-scales. -/
theorem normalizedRaceSup_eq_phaseSup (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    normalizedRaceSup a r = sSup (phaseProfile a r '' betaOrbitClosure) := by
  have hf := continuous_phaseProfile_at_params hRH ha hr
  have hb := isCompact_betaOrbitClosure.bddAbove_image hf.continuousOn
  have hsub : range (normalizedRaceValue a r) ⊆ phaseProfile a r '' betaOrbitClosure := by
    rintro _ ⟨y,rfl⟩
    exact ⟨betaPhaseOrbit y, subset_closure (mem_range_self y), phaseProfile_orbit a r y⟩
  apply le_antisymm (csSup_le_csSup hb (range_nonempty _) hsub)
  apply csSup_le (betaOrbitClosure_nonempty.image _)
  rintro _ ⟨u,hu,rfl⟩
  apply le_on_closure (g := fun _ ↦ normalizedRaceSup a r) _ hf.continuousOn continuousOn_const hu
  rintro _ ⟨y,rfl⟩
  rw [phaseProfile_orbit]
  exact le_csSup (hb.mono hsub) (mem_range_self y)

/-- The maximum is attained on the phase closure, even when no real log-scale attains it. -/
theorem normalizedRaceSup_attained (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ u ∈ betaOrbitClosure, phaseProfile a r u = normalizedRaceSup a r ∧
      ∀ v ∈ betaOrbitClosure, phaseProfile a r v ≤ phaseProfile a r u := by
  have hf := continuous_phaseProfile_at_params hRH ha hr
  obtain ⟨u,hu,hmax,h⟩ := isCompact_betaOrbitClosure.exists_sSup_image_eq_and_ge betaOrbitClosure_nonempty hf.continuousOn
  exact ⟨u,hu,(normalizedRaceSup_eq_phaseSup hRH ha hr |>.trans hmax).symm,h⟩

/-- The supremum of `H(1/2,y)` varies jointly continuously with sharpness and order. -/
theorem continuousOn_normalizedRaceSup (hRH : RH4) :
    ContinuousOn (fun q : ℝ × ℝ ↦ normalizedRaceSup q.1 q.2) PositiveRaceParameters := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := isCompact_betaOrbitClosure.continuous_sSup (f := fun (p : PositiveRaceParameters) u ↦ phaseProfile p.val.1 p.val.2 u)
    (continuous_phaseProfile hRH)
  exact h.congr (fun q ↦ (normalizedRaceSup_eq_phaseSup hRH q.property.1 q.property.2).symm)

end Fujii
