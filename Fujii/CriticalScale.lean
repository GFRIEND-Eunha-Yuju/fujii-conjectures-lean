import Fujii.HalfOrbit

/-! The compact maximum argument transferring the second term of the central expansion
to the arithmetic scale. The derivative is the actual termwise derivative on the phase group. -/
noncomputable section
open Set Filter Complex
open scoped Topology
namespace Fujii

def phaseLead (a r : ℝ) (u : BetaPhaseSpace) : ℝ :=
  (-mellinSymbol a r (1/2) / 2 - phaseWave a r u).re

def phaseDerivativeWave (a r : ℝ) (u : BetaPhaseSpace) : ℂ :=
  ∑' z : StripZero, (zeroMultiplicity z : ℂ) * deriv (mellinSymbol a r) (vertical (1/2) z.val.im) * (u z : ℂ)

def phaseSlope (a r : ℝ) (u : BetaPhaseSpace) : ℝ :=
  (-deriv (mellinSymbol a r) (1/2) / 2 - phaseDerivativeWave a r u).re

lemma phaseLead_orbit (a r y : ℝ) : phaseLead a r (betaPhaseOrbit y) = (spectralProfile a r (1/2) y).re := by
  simp only [phaseLead, spectralProfile, phaseWave_orbit, ofReal_div, ofReal_one, ofReal_ofNat]

lemma phaseSlope_orbit (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    phaseSlope a r (betaPhaseOrbit y) = (deriv (fun σ : ℝ ↦ spectralProfile a r σ y) (1/2)).re := by
  have hc : (1/2 : ℝ) ∈ Ioo (5/16) (11/16) := by constructor <;> norm_num
  rw [spectralProfile_deriv_sigma hRH ha hr hc, (hasDerivAt_zeroWave_sigma hRH ha hr hc y).deriv]
  have hsum : phaseDerivativeWave a r (betaPhaseOrbit y) = ∑' ρ, zeroWaveSigmaTerm 1 a r (1/2) y ρ := by
    unfold phaseDerivativeWave
    apply tsum_congr
    intro z
    simp only [zeroWaveSigmaTerm, iteratedDeriv_one, betaPhaseOrbit, Circle.coe_exp, ofReal_mul]
    rw [show (z.val.im:ℂ) * (y:ℂ) * I = I * (z.val.im:ℂ) * (y:ℂ) by ring]
  unfold phaseSlope
  rw [hsum]
  simp only [ofReal_div, ofReal_one, ofReal_ofNat]

lemma continuous_phaseSlope (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : Continuous (phaseSlope a r) := by
  have hc : (1/2 : ℝ) ∈ Icc (5/16) (11/16) := by constructor <;> norm_num
  have hsum := zeroWaveSigmaTerm_norm_summable hRH ha hr hc 1 0
  simp only [zeroWaveSigmaTerm, iteratedDeriv_one, ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hsum
  have hW : Continuous (phaseDerivativeWave a r) := by
    unfold phaseDerivativeWave
    apply continuous_tsum (fun z ↦ ?_) hsum
    · intro z u
      rw [norm_mul, Circle.norm_coe, mul_one]
    · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply z))
  exact Complex.continuous_re.comp (continuous_const.sub hW)

lemma mellinSymbol_center_re_pos {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 < (mellinSymbol a r (1/2)).re := by
  simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using symbol_axis_re_pos ha (by norm_num : (0:ℝ) < 1/2) r

lemma phaseLead_eq_profile {a : ℝ} (ha : 0 < a) (r : ℝ) (u : BetaPhaseSpace) :
    phaseLead a r u = phaseProfile a r u * (mellinSymbol a r (1/2)).re / 2 := by
  have hc  := mellinSymbol_center_re_pos ha r
  unfold phaseLead phaseProfile
  field_simp [hc.ne']

lemma continuous_phaseLead (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : Continuous (phaseLead a r) := by
  rw [funext (phaseLead_eq_profile ha r)]
  exact ((continuous_phaseProfile_at_params hRH ha hr).mul continuous_const).div_const (2:ℝ)

/-- Both the leading term and the derivative are kept in the compact argument. The minimum
of `max (-F) D` is strictly positive by positivity of `D` on the zero set of `F`. -/
lemma uniform_second_term {G : Type*} [TopologicalSpace G] [CompactSpace G] [Nonempty G]
    {F D : G → ℝ} (hF : Continuous F) (hD : Continuous D)
    (hneg : ∀ u, F u ≤ 0) (hpos : ∀ u, F u = 0 → 0 < D u) :
    ∃ δ > 0, ∀ᶠ y : ℝ in atTop, ∀ u, y*F u - D u ≤ -δ := by
  let g := fun u ↦ max (-F u) (D u)
  have hg : Continuous g := hF.neg.max hD
  have hstrict (u : G) : 0 < g u := by
    rcases (hneg u).lt_or_eq with h|h
    · exact (neg_pos.mpr h).trans_le (le_max_left ..)
    · exact (hpos u h).trans_le (le_max_right ..)
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty hD.continuousOn
  refine ⟨g m, hstrict m, ?_⟩
  filter_upwards [eventually_ge_atTop ((g m - D b) / g m), eventually_ge_atTop (0:ℝ)] with y hy hy₀
  intro u
  have he : g m ≤ max (-F u) (D u) := hm (mem_univ u)
  rcases le_max_iff.mp he with h|h
  · have hprod := (div_le_iff₀ (hstrict m)).mp hy
    have hmul := mul_le_mul_of_nonneg_left (show F u ≤ -(g m) by linarith) hy₀
    have hb' : D b ≤ D u := hb (mem_univ u)
    rw [mul_neg] at hmul
    linarith only [hprod, hmul, hb']
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hy₀ (hneg u), h]

/-- The upper bound on the real observable obtained from a complex two-term expansion. -/
lemma real_expansion_upper {A : ℝ} {F D : ℂ} {C y : ℝ}
    (he : ‖(A:ℂ) - (F-D/(y:ℂ))‖ ≤ C/y^2) : A ≤ F.re - D.re / y + C/y^2 := by
  have h := (Complex.re_le_norm ((A:ℂ) - (F-D/(y:ℂ)))).trans he
  rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_re, Complex.div_ofReal_re] at h
  linarith

/-- The arithmetic conclusion of the compact second-term argument in logarithmic coordinates. -/
theorem critical_log_bound_of_phaseSlope (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hpeak : normalizedRaceSup a r = 0)
    (hslope : ∀ u : BetaPhaseGroup, phaseProfile a r u.val = 0 → 0 < phaseSlope a r u.val) :
    ∃ c > 0, ∀ᶠ y : ℝ in atTop, y^2 * Real.exp (-y/2) * fractionalRace a r (Real.exp y) ≤ -c := by
  have hm  := mellinSymbol_center_re_pos ha r
  have hF (u : BetaPhaseGroup) : phaseLead a r u.val ≤ 0 := by
    rw [phaseLead_eq_profile ha]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      ((phaseProfile_le_peak hRH ha hr u).trans_eq hpeak) hm.le) (by norm_num)
  have hD (u : BetaPhaseGroup) (hu : phaseLead a r u.val = 0) : 0 < phaseSlope a r u.val := by
    apply hslope u
    rw [phaseLead_eq_profile ha] at hu
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hu).resolve_right (by norm_num))).resolve_right hm.ne'
  obtain ⟨δ,hδ,hgap⟩ := uniform_second_term
    ((continuous_phaseLead hRH ha hr).comp continuous_subtype_val)
    ((continuous_phaseSlope hRH ha hr).comp continuous_subtype_val) hF hD
  obtain ⟨C,_,he⟩ := fractionalFormula_uniform_box (a₁ := a) (r₁ := r) hRH ha hr
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hgap,he,eventually_ge_atTop (C/(δ/2)),eventually_gt_atTop (0:ℝ)] with y hg hform hlarge hy
  let u : BetaPhaseGroup := ⟨betaPhaseOrbit y, betaPhaseOrbit_mem_group y⟩
  have hsg := hg u
  change y * phaseLead a r (betaPhaseOrbit y) - phaseSlope a r (betaPhaseOrbit y) ≤ -δ at hsg
  rw [phaseLead_orbit, phaseSlope_orbit hRH ha hr] at hsg
  have he' := hform a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩
  rw [← Complex.ofReal_mul] at he'
  have hmain := mul_le_mul_of_nonneg_left (real_expansion_upper he') hy.le
  have hCY : C/y ≤ δ/2 := (div_le_iff₀ hy).mpr (by linarith only [(div_le_iff₀ (half_pos hδ)).mp hlarge])
  have hdis (x z : ℝ) : y*(x-z/y+C/y^2) = y*x-z+C/y := by field_simp
  rw [hdis] at hmain
  linarith only [hmain,hsg,hCY]

lemma atBot_of_critical_log_bound {S : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ y : ℝ in atTop, y^2 * Real.exp (-y/2) * S (Real.exp y) ≤ -c) : Tendsto S atTop atBot := by
  have hscale : Tendsto (fun y : ℝ ↦ y^2 * Real.exp (-y/2)) atTop (𝓝 0) := by
    have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul 4
    apply (show Tendsto (fun y : ℝ ↦ 4*((y/2)^2 * Real.exp (-(y/2)))) atTop (𝓝 0) by simpa using he).congr
    intro y
    rw [neg_div]; ring
  have hlim : Tendsto (fun y : ℝ ↦ S (Real.exp y)) atTop atBot := by
    apply tendsto_atBot.2
    intro B
    have hB := (hscale.mul_const B).eventually_const_lt (show -c < 0*B by linarith)
    filter_upwards [h,hB,eventually_gt_atTop (0:ℝ)] with y hb hB hy
    apply (mul_le_mul_iff_right₀ (mul_pos (pow_pos hy 2) (Real.exp_pos (-y/2)))).mp
    exact hb.trans hB.le
  apply (hlim.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  change S (Real.exp (Real.log X)) = S X
  rw [Real.exp_log hX]

end Fujii
