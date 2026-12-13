import Fujii.CriticalCurve

/-! On a compact part of the critical curve both the coefficient in the endpoint bound
and the first scale where the bound holds may be chosen uniformly (Theorem 3.3). -/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace Fujii

private lemma continuousAt_digamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt Complex.digamma s := by
  apply (analyticOnNhd_logGamma s hs).deriv.continuousAt.congr_of_eventuallyEq
  filter_upwards [isOpen_rightHalfPlane.mem_nhds hs] with z hz
  exact (hasDerivAt_logGamma_digamma hz).deriv.symm

/-- The complex derivative in the Mellin variable varies continuously in the parameters. -/
theorem continuousAt_deriv_mellinSymbol_params {p : ℝ × ℝ} (ha : 0 < p.1) {s : ℂ}
    (hs : 0 < s.re) : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (mellinSymbol q.1 q.2) s) p := by
  have ha' : (p.1 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have harg : ContinuousAt (fun q : ℝ × ℝ ↦ s / (q.1 : ℂ)) p := by fun_prop (disch := exact ha')
  have hψ := (continuousAt_digamma_of_re_pos (s := s / (p.1 : ℂ)) (by simpa using div_pos hs ha)).comp (f := fun q : ℝ × ℝ ↦ s / (q.1 : ℂ)) harg
  have h₁ : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) p := by fun_prop
  have h₂ : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p := by fun_prop
  apply ((continuousAt_mellinSymbol_params ha hs).mul ((h₂.mul hψ).div h₁ ha')).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_const_lt ha] with q hq
  exact (hasDerivAt_mellinSymbol_digamma hq q.2 hs).deriv

private abbrev ParameterPhase := PositiveRaceParameters × BetaPhaseSpace

private lemma continuous_phaseDerivativeWave_params (hRH : RH4) :
    Continuous fun x : ParameterPhase ↦ phaseDerivativeWave x.1.val.1 x.1.val.2 x.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := x.1.val.1
  let r := x.1.val.2
  have ha : 0 < a := x.1.property.1
  have hr : 0 < r := x.1.property.2
  have hp : Continuous (fun v : ParameterPhase ↦ v.1.val) := continuous_subtype_val.comp continuous_fst
  have hca := (continuous_fst.comp hp).tendsto x
  have hcr := (continuous_snd.comp hp).tendsto x
  have hc : (1/2 : ℝ) ∈ Icc (5/16) (11/16) := by constructor <;> norm_num
  obtain ⟨B, _, hb⟩ := zeroWaveSigmaTerm_norm_le_box (a₁ := a+1) (r₁ := r+1) (half_pos ha) (half_pos hr) 1
  let term (v : ParameterPhase) (ρ : StripZero) := (zeroMultiplicity ρ : ℂ) *
    deriv (mellinSymbol v.1.val.1 v.1.val.2) (vertical (1/2) ρ.val.im) * (v.2 ρ : ℂ)
  apply tendsto_tsum_of_dominated_convergence (f := term) (g := term x)
    ((betaZero_weight_summable hRH).mul_left B)
  · intro ρ
    have hM := (continuousAt_deriv_mellinSymbol_params ha (s := vertical (1/2) ρ.val.im) (by simp)).comp
      (f := fun v : ParameterPhase ↦ v.1.val) hp.continuousAt
    have hu : Continuous fun v : ParameterPhase ↦ (v.2 ρ : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply ρ).comp continuous_snd)
    exact ((continuousAt_const.mul hM).mul hu.continuousAt).tendsto
  · filter_upwards [hca.eventually_const_lt (show a/2 < a by linarith), hca.eventually_lt_const (show a < a+1 by linarith),
      hcr.eventually_const_lt (show r/2 < r by linarith), hcr.eventually_lt_const (show r < r+1 by linarith)] with v ha₀ ha₁ hr₀ hr₁ ρ
    have h := hb v.1.val.1 ⟨ha₀.le,ha₁.le⟩ v.1.val.2 ⟨hr₀.le,hr₁.le⟩ (1/2) hc 0 ρ
    simpa only [term, zeroWaveSigmaTerm, iteratedDeriv_one, norm_mul, Circle.norm_coe,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using h

lemma continuous_phaseSlope_params (hRH : RH4) : Continuous fun x : PositiveRaceParameters × BetaPhaseSpace ↦
    phaseSlope x.1.val.1 x.1.val.2 x.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  have hp : Continuous (fun v : ParameterPhase ↦ v.1.val) := continuous_subtype_val.comp continuous_fst
  have hM := (continuousAt_deriv_mellinSymbol_params x.1.property.1 (s := 1/2) (by norm_num)).comp
    (f := fun v : ParameterPhase ↦ v.1.val) hp.continuousAt
  exact Complex.continuous_re.continuousAt.comp ((hM.neg.div_const 2).sub (continuous_phaseDerivativeWave_params hRH).continuousAt)

lemma continuous_phaseLead_params (hRH : RH4) : Continuous fun x : PositiveRaceParameters × BetaPhaseSpace ↦
    phaseLead x.1.val.1 x.1.val.2 x.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  have hp : Continuous (fun v : ParameterPhase ↦ v.1.val) := continuous_subtype_val.comp continuous_fst
  have hM := (continuousAt_mellinSymbol_params x.1.property.1 (s := 1/2) (by norm_num)).comp
    (f := fun v : ParameterPhase ↦ v.1.val) hp.continuousAt
  exact Complex.continuous_re.continuousAt.comp ((hM.neg.div_const 2).sub (continuous_phaseWave hRH).continuousAt)

private lemma lead_nonpos_at_critical_peak (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hz : normalizedRaceSup a r = 0) (u : BetaPhaseGroup) : phaseLead a r u.val ≤ 0 := by
  rw [phaseLead_eq_profile ha]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    ((phaseProfile_le_peak hRH ha hr u).trans_eq hz) (mellinSymbol_center_re_pos ha r).le) (by norm_num)

private lemma slope_pos_of_lead_zero (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hz : normalizedRaceSup a r = 0) (u : BetaPhaseGroup) (hu : phaseLead a r u.val = 0) :
    0 < phaseSlope a r u.val := by
  apply phaseSlope_pos_at_zero_maximum hRH ha hr hz u
  rw [phaseLead_eq_profile ha] at hu
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hu).resolve_right (by norm_num))).resolve_right
    (mellinSymbol_center_re_pos ha r).ne'

private lemma uniform_phase_gap (hRH : RH4) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hpos : K ⊆ PositiveRaceParameters) (hpeak : ∀ p ∈ K, normalizedRaceSup p.1 p.2 = 0) :
    ∃ δ > 0, ∀ᶠ y : ℝ in atTop, ∀ p ∈ K, ∀ u : BetaPhaseGroup,
      y * phaseLead p.1 p.2 u.val - phaseSlope p.1 p.2 u.val ≤ -δ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  let embed (x : K × BetaPhaseGroup) : ParameterPhase := (⟨x.1.val,hpos x.1.property⟩, x.2.val)
  have hemb : Continuous embed :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk (continuous_subtype_val.comp continuous_snd)
  let F := (fun x : ParameterPhase ↦ phaseLead x.1.val.1 x.1.val.2 x.2) ∘ embed
  let D := (fun x : ParameterPhase ↦ phaseSlope x.1.val.1 x.1.val.2 x.2) ∘ embed
  have hF : Continuous F := (continuous_phaseLead_params hRH).comp (f := embed) hemb
  have hD : Continuous D := (continuous_phaseSlope_params hRH).comp (f := embed) hemb
  have hn (x : K × BetaPhaseGroup) : F x ≤ 0 := lead_nonpos_at_critical_peak hRH
    (hpos x.1.property).1 (hpos x.1.property).2 (hpeak x.1.val x.1.property) x.2
  have hd (x : K × BetaPhaseGroup) : F x = 0 → 0 < D x := slope_pos_of_lead_zero hRH
    (hpos x.1.property).1 (hpos x.1.property).2 (hpeak x.1.val x.1.property) x.2
  obtain ⟨δ, hδ, hgap⟩ := uniform_second_term hF hD hn hd
  exact ⟨δ, hδ, hgap.mono fun _ hg p hp u ↦ hg (⟨p,hp⟩, u)⟩

private lemma endpoint_remainder_bound {δ C y w S f d : ℝ} (hδ : 0 < δ) (hy : 0 < y)
    (hlarge : C / (δ/2) ≤ y) (hgap : y*f-d ≤ -δ) (h : y*w*S ≤ f - d/y + C/y^2) :
    y^2*w*S ≤ -(δ/2) := by
  have hCY : C/y ≤ δ/2 := (div_le_iff₀ hy).mpr (by linarith only [(div_le_iff₀ (half_pos hδ)).mp hlarge])
  have hdis : y*(f-d/y+C/y^2) = y*f-d+C/y := by field_simp
  have hm := mul_le_mul_of_nonneg_left h hy.le
  rw [hdis] at hm
  linarith only [hm,hgap,hCY]

/-- Uniform second-term arithmetic bound on any compact family of central spectral zeros. -/
theorem critical_log_bound_uniform_compact (hRH : RH4) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hpos : K ⊆ PositiveRaceParameters) (hpeak : ∀ p ∈ K, normalizedRaceSup p.1 p.2 = 0) :
    ∃ c > 0, ∀ᶠ y : ℝ in atTop, ∀ p ∈ K,
      y^2 * Real.exp (-y/2) * fractionalRace p.1 p.2 (Real.exp y) ≤ -c := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ hp ↦ (he ▸ hp : _ ∈ (∅ : Set (ℝ × ℝ))).elim⟩
  obtain ⟨δ,hδ,hgap⟩ := uniform_phase_gap hRH hK hne hpos hpeak
  obtain ⟨C,_,Y,hform⟩ := fractionalFormula_uniform_compact hRH hK hpos
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hgap,eventually_ge_atTop Y,eventually_ge_atTop (C/(δ/2)),eventually_gt_atTop (0:ℝ)] with y hg hyY hlarge hy
  intro p hp
  have hsg := hg p hp ⟨betaPhaseOrbit y, betaPhaseOrbit_mem_group y⟩
  simp only [phaseLead_orbit, phaseSlope_orbit hRH (hpos hp).1 (hpos hp).2] at hsg
  have he := hform y hyY p hp
  rw [← Complex.ofReal_mul] at he
  exact endpoint_remainder_bound hδ hy hlarge hsg (real_expansion_upper he)

/-- One positive constant and one starting scale work for every sharpness in `I`,
with order exactly `r_c(a)`. The scale and constant are chosen before `a`. -/
theorem fractionalRace_criticalOrder_uniform_compact (hRH : RH4) {I : Set ℝ} (hI : IsCompact I)
    (hpos : I ⊆ Ioi 0) : ∃ c > 0, ∀ᶠ X : ℝ in atTop, ∀ a ∈ I,
    fractionalRace a (criticalOrder a) X ≤ -c * Real.sqrt X / (Real.log X)^2 := by
  let graph (a : ℝ) : ℝ × ℝ := (a,criticalOrder a)
  have hG : IsCompact (graph '' I) := hI.image_of_continuousOn
    (continuousOn_id.prodMk ((continuousOn_criticalOrder hRH).mono hpos))
  have hs (a : ℝ) (ha : a ∈ I) := criticalOrder_spec_of_strictAnti hRH (hpos ha) (peak_strictAnti_order hRH (hpos ha))
  have hP : graph '' I ⊆ PositiveRaceParameters := by
    rintro _ ⟨a,ha,rfl⟩; exact ⟨hpos ha,(hs a ha).1⟩
  have hZ : ∀ p ∈ graph '' I, normalizedRaceSup p.1 p.2 = 0 := by
    rintro _ ⟨a,ha,rfl⟩; exact (hs a ha).2
  obtain ⟨c,hc,hlog⟩ := critical_log_bound_uniform_compact hRH hG hP hZ
  refine ⟨c,hc,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hlog,eventually_gt_atTop (1:ℝ)] with X h hX
  intro a ha
  have hX0 := zero_lt_one.trans hX
  have hw : Real.exp (-Real.log X / 2) = (Real.sqrt X)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX0, ← Real.exp_neg]; congr 1; ring
  have hb := h (graph a) ⟨a,ha,rfl⟩
  change (Real.log X)^2 * Real.exp (-Real.log X / 2) * fractionalRace a (criticalOrder a) (Real.exp (Real.log X)) ≤ -c at hb
  rw [Real.exp_log hX0,hw] at hb
  apply (le_div_iff₀ (pow_pos (Real.log_pos hX) 2)).mpr
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hX0)).mp
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hb

end Fujii
