import Fujii.RaceMultiplierAverage
import Fujii.AllScaleOrder

/-! Transport of the prime-race sign and of admissible orders by Mellin-line averaging. -/

noncomputable section
open MeasureTheory Set
namespace Fujii

private lemma raceLineProfile_nonpos_iff {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r y : ℝ) :
    raceLineProfile a r d y ≤ 0 ↔ fractionalRace a r (Real.exp y) ≤ 0 := by
  rw [raceLineProfile, div_le_iff₀ (symbol_axis_re_pos ha hd r), zero_mul]
  constructor
  · intro h
    by_contra! hpos
    exact h.not_gt (mul_pos (Real.exp_pos _) hpos)
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le

private lemma raceLineProfile_neg_iff {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r y : ℝ) :
    raceLineProfile a r d y < 0 ↔ fractionalRace a r (Real.exp y) < 0 := by
  rw [raceLineProfile, div_lt_iff₀ (symbol_axis_re_pos ha hd r), zero_mul]
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (mul_nonneg (Real.exp_pos _).le hn)
  · exact mul_neg_of_pos_of_neg (Real.exp_pos _)

/-- Nonpositivity at every positive scale is preserved under a nonnegative jump-density difference. -/
theorem fractionalRace_nonpos_of_levyDensityDiff_nonneg {a₁ r₁ a₂ r₂ d : ℝ}
    (ha₁ : 0 < a₁) (hr₁ : 0 < r₁) (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) (hd : 1 < d)
    (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ d v)
    (hsrc : ∀ X > 0, fractionalRace a₁ r₁ X ≤ 0) : ∀ X > 0, fractionalRace a₂ r₂ X ≤ 0 := by
  obtain ⟨P, havg⟩ := exists_raceLineProfile_translationAverage ha₁ hr₁ ha₂ hr₂ hd hD
  intro X hX
  have hdest : raceLineProfile a₂ r₂ d (Real.log X) ≤ 0 := by
    rw [havg]
    exact integral_nonpos fun z ↦ (raceLineProfile_nonpos_iff ha₁ (zero_lt_one.trans hd) _ _).2
      (hsrc _ (Real.exp_pos _))
  simpa only [Real.exp_log hX] using (raceLineProfile_nonpos_iff ha₂ (zero_lt_one.trans hd) _ _).1 hdest

/-- Strict negativity at every positive scale is preserved by the same probability average. -/
theorem fractionalRace_neg_of_levyDensityDiff_nonneg {a₁ r₁ a₂ r₂ d : ℝ}
    (ha₁ : 0 < a₁) (hr₁ : 0 < r₁) (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) (hd : 1 < d)
    (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ d v)
    (hsrc : ∀ X > 0, fractionalRace a₁ r₁ X < 0) : ∀ X > 0, fractionalRace a₂ r₂ X < 0 := by
  obtain ⟨P, havg⟩ := exists_raceLineProfile_translationAverage ha₁ hr₁ ha₂ hr₂ hd hD
  intro X hX
  let f (z : ℝ) := raceLineProfile a₁ r₁ d (Real.log X + z)
  have hn (z : ℝ) : f z < 0 := (raceLineProfile_neg_iff ha₁ (zero_lt_one.trans hd) _ _).2
    (hsrc _ (Real.exp_pos _))
  have hi : Integrable f (P : Measure ℝ) := integrable_raceLineProfile_translate ha₁ hr₁ hd P _
  have hs : Function.support (-f) = univ := eq_univ_of_forall fun z ↦ neg_ne_zero.mpr (hn z).ne
  have hp : 0 < ∫ z, (-f) z ∂(P : Measure ℝ) :=
    (integral_pos_iff_support_of_nonneg (f := -f) (fun z ↦ (neg_pos.mpr (hn z)).le) hi.neg).2 (by simp [hs])
  have hdest : raceLineProfile a₂ r₂ d (Real.log X) < 0 := by
    rw [havg]
    simpa only [Pi.neg_apply, integral_neg, neg_pos] using hp
  simpa only [Real.exp_log hX] using (raceLineProfile_neg_iff ha₂ (zero_lt_one.trans hd) _ _).1 hdest

/-- Increasing order at fixed positive sharpness preserves membership in the all-scale set. -/
theorem isUpperSet_admissibleOrders {a : ℝ} (ha : 0 < a) : IsUpperSet (admissibleOrders a) := by
  intro r₁ r₂ hle hmem
  rcases hle.eq_or_lt with rfl | hlt
  · exact hmem
  · have hr₂ := hmem.1.trans hlt
    exact ⟨hr₂, fractionalRace_nonpos_of_levyDensityDiff_nonneg ha hmem.1 ha hr₂ (d := 2) (by norm_num)
      (fun v hv ↦ (levyDensityDiff_pos_of_r_lt ha hlt hv 2).le) hmem.2⟩

/-- Lowering sharpness at fixed order preserves membership in the all-scale set. -/
theorem admissibleOrders_subset_of_sharpness_le {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) (hle : a₂ ≤ a₁) :
    admissibleOrders a₁ ⊆ admissibleOrders a₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact Subset.rfl
  · intro r hmem
    exact ⟨hmem.1, fractionalRace_nonpos_of_levyDensityDiff_nonneg (ha₂.trans hlt) hmem.1 ha₂ hmem.1
      (d := 2) (by norm_num) (fun v hv ↦ (levyDensityDiff_pos_of_a_lt ha₂ hlt hmem.1 hv 2).le) hmem.2⟩

/-- Increasing the order preserves strict negativity at every scale. -/
theorem fractionalRace_neg_of_order_le {a r₁ r₂ : ℝ} (ha : 0 < a) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hsrc : ∀ X > 0, fractionalRace a r₁ X < 0) : ∀ X > 0, fractionalRace a r₂ X < 0 := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact hsrc
  · exact fractionalRace_neg_of_levyDensityDiff_nonneg ha hr₁ ha (hr₁.trans hlt) (d := 2) (by norm_num)
      (fun v hv ↦ (levyDensityDiff_pos_of_r_lt ha hlt hv 2).le) hsrc

/-- Lowering the sharpness preserves strict negativity at every scale. -/
theorem fractionalRace_neg_of_sharpness_le {a₁ a₂ r : ℝ} (ha₂ : 0 < a₂) (hle : a₂ ≤ a₁) (hr : 0 < r)
    (hsrc : ∀ X > 0, fractionalRace a₁ r X < 0) : ∀ X > 0, fractionalRace a₂ r X < 0 := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact hsrc
  · exact fractionalRace_neg_of_levyDensityDiff_nonneg (ha₂.trans hlt) hr ha₂ hr (d := 2) (by norm_num)
      (fun v hv ↦ (levyDensityDiff_pos_of_a_lt ha₂ hlt hr hv 2).le) hsrc

end Fujii
