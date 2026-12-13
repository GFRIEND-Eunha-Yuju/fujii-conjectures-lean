import Fujii.PhaseMultiplier

/-! Strict comparison of the normalized race maxima in Lemma 3.2. The input is a
strict inequality for phase series under the specified Fourier multiplier. The
summability, upper bound and strict witness for the source race are proved here. -/
noncomputable section
open Set Complex MeasureTheory
open scoped Topology ComplexConjugate

namespace Fujii

/-- Coefficients of the normalized central profile after removing its constant `-1`. -/
def normalizedPhaseCoefficients (a r : ℝ) : PhaseCoefficients := fun z ↦
  (-2 / mellinSymbol a r (1/2)) *
    ((zeroMultiplicity z : ℂ) * mellinSymbol a r (vertical (1/2) z.val.im))

/-- Normalized target symbol divided by the normalized source symbol, at each beta zero. -/
def peakSymbolRatio (a₁ r₁ a₂ r₂ : ℝ) : PhaseCoefficients := fun z ↦
  (mellinSymbol a₂ r₂ (vertical (1/2) z.val.im) / mellinSymbol a₂ r₂ (1/2)) /
    (mellinSymbol a₁ r₁ (vertical (1/2) z.val.im) / mellinSymbol a₁ r₁ (1/2))

/-- The strict action on upper bounds needed for comparison on the compact orbit closure. -/
abbrev StrictPhaseUpper (h : PhaseCoefficients) : Prop :=
  ∀ w : PhaseCoefficients, Summable (fun z ↦ ‖w z‖) → ∀ b : ℝ,
    (∀ v : BetaPhaseGroup, phaseSeries w v.val ≤ b) →
    (∃ v : BetaPhaseGroup, phaseSeries w v.val < b) →
    ∀ u : BetaPhaseGroup, phaseSeries (w * h) u.val < b

lemma normalizedPhaseCoefficients_summable (hRH : RH4) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) : Summable (fun z ↦ ‖normalizedPhaseCoefficients a r z‖) := by
  have hs := betaZero_symbol_norm_summable hRH ha hr (by norm_num : (0 : ℝ) < 1/2)
  simpa only [normalizedPhaseCoefficients, norm_mul, Complex.norm_natCast] using
    hs.mul_left ‖(-2 : ℂ) / mellinSymbol a r (1/2)‖

lemma normalizedPhaseCoefficients_mul_ratio (a₁ r₁ a₂ r₂ : ℝ) :
    normalizedPhaseCoefficients a₁ r₁ * peakSymbolRatio a₁ r₁ a₂ r₂ =
      normalizedPhaseCoefficients a₂ r₂ := by
  funext z
  simp only [Pi.mul_apply, normalizedPhaseCoefficients, peakSymbolRatio]
  field_simp [mellinSymbol_ne_zero]

/-- The constant term of the race profile changes the upper bound for its series by `+1`. -/
lemma phaseSeries_normalizedPhaseCoefficients {a : ℝ} (ha : 0 < a) (r : ℝ)
    (u : BetaPhaseSpace) : phaseSeries (normalizedPhaseCoefficients a r) u = phaseProfile a r u + 1 := by
  have hreal := mellinSymbol_real ha (by norm_num : (0 : ℝ) < 1/2) r
  norm_num only [ofReal_div, ofReal_one, ofReal_ofNat] at hreal
  have hpos : 0 < (mellinSymbol a r (1/2)).re := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
      symbol_axis_re_pos ha (by norm_num : (0 : ℝ) < 1/2) r
  have hcenter : ((mellinSymbol a r (1/2)).re : ℂ) = mellinSymbol a r (1/2) := by
    rw [hreal, ofReal_re]
  have hfactor : (-2 : ℂ) / mellinSymbol a r (1/2) = ((-2 / (mellinSymbol a r (1/2)).re : ℝ) : ℂ) := by
    rw [ofReal_div, ofReal_neg, ofReal_ofNat, hcenter]
  unfold phaseSeries normalizedPhaseCoefficients
  simp_rw [mul_assoc (-2 / mellinSymbol a r (1/2))]
  rw [tsum_mul_left]
  change ((-2 / mellinSymbol a r (1/2)) * phaseWave a r u).re = _
  rw [hfactor, phaseProfile]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, div_ofNat_re, neg_re]
  field_simp [hpos.ne']
  ring

/-- A nonzero coefficient at an actual beta zero excludes every constant profile. -/
theorem phaseProfile_not_constant (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (b : ℝ) :
    ¬ ∀ v : BetaPhaseGroup, phaseProfile a r v.val = b := by
  intro hb
  obtain ⟨z⟩ := stripZero_nonempty
  have hχ := phase_integral_character (fun u ↦ (u z)⁻¹) (continuous_apply z).inv
    (by intros; simp [mul_comm]) (-z.val.im) (by intro y; simp [betaPhaseOrbit])
  simp only [Circle.coe_inv_eq_conj, neg_eq_zero, ite_eq_right (stripZero_im_ne_zero z)] at hχ
  have hc := phaseProfile_fourierCoefficient hRH ha hr z
  simp only [hb, integral_const_mul, hχ, mul_zero] at hc
  have hpos : 0 < (mellinSymbol a r (1/2)).re := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
      symbol_axis_re_pos ha (by norm_num : (0 : ℝ) < 1/2) r
  have hm : (zeroMultiplicity z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (zeroMultiplicity_pos z).ne'
  exact (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num) (ofReal_ne_zero.mpr hpos.ne')))
    (mul_ne_zero hm (mellinSymbol_ne_zero a r _))) hc.symm

theorem exists_phaseProfile_lt_peak (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ v : BetaPhaseGroup, phaseProfile a r v.val < normalizedRaceSup a r := by
  by_contra! h
  exact phaseProfile_not_constant hRH ha hr _ fun v ↦ le_antisymm (phaseProfile_le_peak hRH ha hr v) (h v)

/-- The normalized series has upper bound `peak + 1` on the orbit closure and
is strictly below that bound at some phase. -/
theorem normalizedPhaseSeries_peak_bounds (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∀ v : BetaPhaseGroup, phaseSeries (normalizedPhaseCoefficients a r) v.val ≤ normalizedRaceSup a r + 1) ∧
    (∃ v : BetaPhaseGroup, phaseSeries (normalizedPhaseCoefficients a r) v.val < normalizedRaceSup a r + 1) := by
  obtain ⟨v, hv⟩ := exists_phaseProfile_lt_peak hRH ha hr
  exact ⟨fun u ↦ (phaseSeries_normalizedPhaseCoefficients ha r u.val).trans_le
    (add_le_add (phaseProfile_le_peak hRH ha hr u) le_rfl),
    ⟨v, (phaseSeries_normalizedPhaseCoefficients ha r v.val).trans_lt (add_lt_add_of_lt_of_le hv le_rfl)⟩⟩

/-- A strict multiplier comparing the source and target symbols lowers the actual
supremum over real log-scales. Strictness is evaluated at a maximizing target phase. -/
theorem normalizedRaceSup_lt_of_strictMultiplier (hRH : RH4) {a₁ r₁ a₂ r₂ : ℝ}
    (ha₁ : 0 < a₁) (hr₁ : 0 < r₁) (ha₂ : 0 < a₂) (hr₂ : 0 < r₂)
    (h : StrictPhaseUpper (peakSymbolRatio a₁ r₁ a₂ r₂)) :
    normalizedRaceSup a₂ r₂ < normalizedRaceSup a₁ r₁ := by
  obtain ⟨hub, hlt⟩ := normalizedPhaseSeries_peak_bounds hRH ha₁ hr₁
  obtain ⟨u, hu, hmax, _⟩ := normalizedRaceSup_attained hRH ha₂ hr₂
  have ht := h (normalizedPhaseCoefficients a₁ r₁) (normalizedPhaseCoefficients_summable hRH ha₁ hr₁)
    (normalizedRaceSup a₁ r₁ + 1)
    hub hlt (⟨u, hu⟩ : BetaPhaseGroup)
  rw [normalizedPhaseCoefficients_mul_ratio, phaseSeries_normalizedPhaseCoefficients ha₂ r₂] at ht
  change phaseProfile a₂ r₂ u + 1 < normalizedRaceSup a₁ r₁ + 1 at ht
  rw [hmax] at ht
  linarith only [ht]

/-- In the order direction the larger order is the target of the strict multiplier. -/
theorem peak_strictAnti_order_of_strictMultiplier (hRH : RH4) {a : ℝ} (ha : 0 < a)
    (h : ∀ {s t : ℝ}, 0 < s → s < t → StrictPhaseUpper (peakSymbolRatio a s a t)) :
    StrictAntiOn (normalizedRaceSup a) (Ioi 0) := by
  intro s hs t ht hst
  exact normalizedRaceSup_lt_of_strictMultiplier hRH ha hs ha ht (h hs hst)

/-- In the sharpness direction the smaller sharpness is the target of the strict multiplier. -/
theorem peak_strictMono_sharpness_of_strictMultiplier (hRH : RH4) {r : ℝ} (hr : 0 < r)
    (h : ∀ {a b : ℝ}, 0 < a → a < b → StrictPhaseUpper (peakSymbolRatio b r a r)) :
    StrictMonoOn (fun a ↦ normalizedRaceSup a r) (Ioi 0) := by
  intro a ha b hb hab
  exact normalizedRaceSup_lt_of_strictMultiplier hRH hb hr ha hr (h ha hab)

end Fujii
