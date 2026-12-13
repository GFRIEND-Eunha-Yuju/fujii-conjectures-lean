import Fujii.RaceMultiplierDiagonal

/-! Transport of an admissible order from any positive sharpness to the whole positive axis. -/

noncomputable section
open Set
namespace Fujii

/-- At a larger sharpness, scaling both parameters along the ray through `(a₀,r₀)`
makes the Lévy density difference a positive multiple of the diagonal difference. -/
private theorem levyDensityDiff_scaled_diagonal_nonneg {a₀ r₀ a v : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hle : a₀ ≤ a) (hv : 0 < v) (d : ℝ) :
    0 ≤ levyDensityDiff a₀ r₀ a (r₀ * (a / a₀)) d v := by
  have heq : levyDensityDiff a₀ r₀ a (r₀ * (a / a₀)) d v =
      (r₀ / a₀) * levyDensityDiff a₀ a₀ a a d v := by
    unfold levyDensityDiff
    field_simp [ha₀.ne'] <;> ring
  rw [heq]
  exact mul_nonneg (div_pos hr₀ ha₀).le (levyDensityDiff_diagonal_nonneg ha₀ hle hv d)

/-- A single admissible pair supplies the explicit order `r₀ * max 1 (a / a₀)` at every
positive sharpness. Below the starting sharpness one keeps the order fixed. -/
theorem order_mul_max_ratio_mem_admissibleOrders {a₀ r₀ a : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : r₀ ∈ admissibleOrders a₀) (ha : 0 < a) :
    r₀ * max 1 (a / a₀) ∈ admissibleOrders a := by
  rcases le_total a a₀ with h | h
  · rw [max_eq_left ((div_le_one ha₀).2 h), mul_one]
    exact admissibleOrders_subset_of_sharpness_le ha h hr₀
  · rw [max_eq_right ((one_le_div ha₀).2 h)]
    have hr := mul_pos hr₀.1 (div_pos ha ha₀)
    exact ⟨hr, fractionalRace_nonpos_of_levyDensityDiff_nonneg ha₀ hr₀.1 ha hr
      (d := 2) (by norm_num) (fun v hv ↦ levyDensityDiff_scaled_diagonal_nonneg ha₀ hr₀.1 h hv 2)
      hr₀.2⟩

/-- Nonemptiness at one positive sharpness is equivalent to nonemptiness at any other. -/
theorem admissibleOrders_nonempty_iff_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (admissibleOrders a).Nonempty ↔ (admissibleOrders b).Nonempty := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨_, order_mul_max_ratio_mem_admissibleOrders ha hr hb⟩
  · rintro ⟨r, hr⟩
    exact ⟨_, order_mul_max_ratio_mem_admissibleOrders hb hr ha⟩

/-- One admissible pair gives the positive critical lower bound and an explicit upper bound
for `g` at every sharpness. -/
theorem allScaleOrder_bounds_of_admissible_pair (hRH : RH4) {a₀ r₀ a : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : r₀ ∈ admissibleOrders a₀) (ha : 0 < a) :
    0 < criticalOrder a ∧ criticalOrder a ≤ allScaleOrder a ∧
      allScaleOrder a ≤ r₀ * max 1 (a / a₀) := by
  have hmem := order_mul_max_ratio_mem_admissibleOrders ha₀ hr₀ ha
  exact ⟨(criticalOrder_spec_of_strictAnti hRH ha (peak_strictAnti_order hRH ha)).1,
    criticalOrder_le_allScaleOrder hRH ha ⟨_, hmem⟩, allScaleOrder_le_of_admissible hmem⟩

/-- A positive race at one positive scale forces its order strictly below the attained
all-scale threshold, given a single admissible pair anywhere in the positive quadrant. -/
theorem lt_allScaleOrder_of_positive_race_of_admissible_pair (hRH : RH4) {a₀ r₀ a r X : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : r₀ ∈ admissibleOrders a₀) (ha : 0 < a)
    (hX : 0 < X) (hpos : 0 < fractionalRace a r X) : r < allScaleOrder a := by
  have hmem := order_mul_max_ratio_mem_admissibleOrders ha₀ hr₀ ha
  have hg := allScaleOrder_mem hRH ha ⟨_, hmem⟩
  by_contra! hle
  exact ((isUpperSet_admissibleOrders ha hle hg).2 X hX).not_gt hpos

end Fujii
