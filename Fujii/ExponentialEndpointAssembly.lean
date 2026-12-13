import Fujii.EffectiveSquares
import Fujii.ExponentialThreshold
import Fujii.RaceMultiplierDiagonal

/-! # The exponential endpoint in §2

On `RH4`, the vanishing normalized spectral supremum is equivalent to the
least-upper-bound condition for the signed zero series of Lemma 2.1. This
identifies the critical exponent in that lemma with `alphaStar`.

The conditional route here uses `DusartLower599` and a smoothed Mangoldt bound
at `alphaStar` for `X ≥ 10^6`. The proof of Lemma 2.1 in `Fujii` uses a weaker
second coefficient `4/5` on a bounded intermediate interval. `PrimeRouteReview.FiniteRHJoin`
combines this estimate with the finite-height result for ordinary zeta.
-/

noncomputable section
open Set Filter
namespace Fujii
open EffectiveAssembly

/-- At order one the normalized spectral profile is the signed §2 oscillation
minus its square bias, divided by that same bias. -/
theorem normalizedRaceValue_one_eq_oscillation (hRH : RH4) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    normalizedRaceValue a 1 y = (oscillation a y - squareMean a) / squareMean a := by
  have hw : oscillation a y = -(zeroWave a 1 (1 / 2) y).re := by
    unfold EffectiveAssembly.oscillation zeroWave
    congr 2
    apply tsum_congr
    intro ρ
    have hρ : vertical (1 / 2) ρ.val.im = ρ.val :=
      Complex.ext (by rw [vertical_re, re_stripZero hRH]) (by simp)
    rw [hρ, mellinSymbol_one ha ρ.property.1]
  have hbias : squareMean a = (mellinSymbol a 1 (1 / 2)).re / 2 := by
    have haxis := symbol_axis_re ha (by norm_num : (0 : ℝ) < 1 / 2) 1
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Real.rpow_one] at haxis
    rw [squareMean_eq_gamma_div ha, haxis]
    simp only [div_div, mul_comm a 2]
  rw [normalizedRaceValue, spectralRaceValue, hw, hbias]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re]
  field_simp [(mellinSymbol_center_re_pos ha 1).ne']
  ring

/-- The zero of the normalized supremum is exactly the square-bias least
upper bound of the oscillation over real log-scales. -/
theorem normalizedRaceSup_one_eq_zero_iff_isLUB_oscillation (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    normalizedRaceSup a 1 = 0 ↔ IsLUB (range (oscillation a)) (squareMean a) := by
  have hm : 0 < squareMean a :=
    Real.Gamma_pos_of_pos (show 0 < 1 + 1 / (2 * a) by positivity)
  let e : ℝ ≃o ℝ := (OrderIso.mulRight₀ (squareMean a) hm).trans (OrderIso.addRight (squareMean a))
  have hmap : e ∘ normalizedRaceValue a 1 = oscillation a := by
    funext y
    change normalizedRaceValue a 1 y * squareMean a + squareMean a = oscillation a y
    rw [normalizedRaceValue_one_eq_oscillation hRH ha, div_mul_cancel₀ _ hm.ne', sub_add_cancel]
  have hzero : e 0 = squareMean a := by
    change 0 * squareMean a + squareMean a = _
    simp
  have hb : BddAbove (range (normalizedRaceValue a 1)) := by
    refine ⟨normalizedRaceSup a 1, ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa only [phaseProfile_orbit] using
      phaseProfile_le_peak hRH ha one_pos ⟨betaPhaseOrbit y, betaPhaseOrbit_mem_group y⟩
  have hsup : IsLUB (range (normalizedRaceValue a 1)) (normalizedRaceSup a 1) :=
    isLUB_csSup (range_nonempty _) hb
  calc
    normalizedRaceSup a 1 = 0 ↔ IsLUB (range (normalizedRaceValue a 1)) 0 :=
      ⟨fun h ↦ h ▸ hsup, fun h ↦ hsup.unique h⟩
    _ ↔ IsLUB (e '' range (normalizedRaceValue a 1)) (e 0) := e.isLUB_image'.symm
    _ ↔ IsLUB (range (oscillation a)) (squareMean a) := by rw [← range_comp, hmap, hzero]

/-- Among positive exponents the spectral condition of Lemma 2.1 singles out `alphaStar`. -/
theorem isLUB_oscillation_iff_eq_alphaStar (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    IsLUB (range (oscillation a)) (squareMean a) ↔ a = alphaStar :=
  (normalizedRaceSup_one_eq_zero_iff_isLUB_oscillation hRH ha).symm.trans
    ((normalizedRaceSup_sign_criticalOrder hRH ha one_pos).2.1.trans
      (eq_comm.trans (criticalOrder_eq_one_iff_eq_alphaStar hRH ha)))

/-- The endpoint satisfies the least-upper-bound hypothesis of the effective estimate. -/
theorem alphaStar_isLUB_oscillation (hRH : RH4) :
    IsLUB (range (oscillation alphaStar)) (squareMean alphaStar) :=
  (isLUB_oscillation_iff_eq_alphaStar hRH (alphaStar_pos hRH)).2 rfl

section EffectiveEndpoint

variable (hRH : RH4) (hD : EffectiveSquares.DusartLower599)
  (hM : ∀ X : ℝ, (10 : ℝ)^6 ≤ X → MangoldtUpperAt alphaStar X)
include hRH hD hM

/-- Lemma 2.1 at its unique exponent, with its strict margin from the inclusive cutoff. -/
theorem lemma_two_one_of_dusart_mangoldt :
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10 : ℝ)^6 ≤ X → expRace alphaStar X < -0.8 * Real.sqrt X / (Real.log X)^2) := by
  have ha := (alphaStar_spec hRH).1
  exact lemma_two_one_of_inputs ha.1.le ha.2.le hM
    (fun _ hX ↦ EffectiveSquares.squareLowerAt_of_dusart hD ha.1.le hX) (alphaStar_isLUB_oscillation hRH)

/-- Theorem 2.2. The descending side includes the critical exponent, and strict
negativity holds at every positive scale on this side. -/
theorem theorem_two_two_of_dusart_mangoldt :
    alphaStar ∈ Ioo 10 45 ∧
    (∀ a > 0, a ≤ alphaStar → (∀ X > 0, expRace a X < 0) ∧ Tendsto (expRace a) atTop atBot) ∧
    (∀ a > alphaStar, limsup (fun X ↦ (expRace a X : EReal)) atTop = ⊤ ∧
      liminf (fun X ↦ (expRace a X : EReal)) atTop = ⊥) := by
  have hend := (lemma_two_one_of_dusart_mangoldt hRH hD hM).1
  exact ⟨(alphaStar_spec hRH).1, fun _ ha hle ↦
    ⟨expRace_neg_of_sharpness_le ha hle hend, (expRace_tendsto_atBot_iff_le_alphaStar hRH ha).2 hle⟩,
    fun _ ha ↦ expRace_limsup_liminf_of_alphaStar_lt hRH ha⟩

/-- The base exponential has strict sign on every positive scale, as needed for integer iteration. -/
theorem expRace_one_neg_of_dusart_mangoldt : ∀ X > 0, expRace 1 X < 0 := by
  have h := theorem_two_two_of_dusart_mangoldt hRH hD hM
  exact (h.2.1 1 one_pos ((by norm_num : (1 : ℝ) ≤ 10).trans h.1.1.le)).1

/-- Theorem 2.3. For each positive integer order the race has strict sign and
diverges to minus infinity. Its inverse-scale negative is completely monotone exactly from order two. -/
theorem theorem_two_three_of_dusart_mangoldt {k : ℕ} (hk : 1 ≤ k) :
    (∀ X > 0, race (integerKernel k) X < 0) ∧ Tendsto (race (integerKernel k)) atTop atBot ∧
      (CompletelyMonotone (integerObservable k) ↔ 2 ≤ k) :=
  theorem_two_three_of_expRace_neg hRH (expRace_one_neg_of_dusart_mangoldt hRH hD hM) hk

end EffectiveEndpoint
end Fujii
