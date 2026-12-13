import Fujii.RaceMultiplierSign
import Fujii.ExponentialSlice

/-! Diagonal order–sharpness comparison and the all-scale upper interval in §3. -/

noncomputable section
open Set
namespace Fujii

/-- On the positive diagonal, increasing the common parameter increases the jump density.
Convexity of the exponential is applied at `-b*v` and `0` with weight `a/b`. -/
theorem levyDensityDiff_diagonal_nonneg {a b v : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hv : 0 < v) (d : ℝ) : 0 ≤ levyDensityDiff a a b b d v := by
  have hb : 0 < b := ha.trans_le hab
  have hw : a / b ≤ 1 := (div_le_one hb).2 hab
  have hcancel : b * (a / b) = a := by field_simp
  have harg : a / b * (-b * v) = -a * v := by field_simp
  have hconv := convexOn_exp.2 (mem_univ (-b * v)) (mem_univ (0 : ℝ))
    (div_nonneg ha.le hb.le) (sub_nonneg.mpr hw) (by ring : a / b + (1 - a / b) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, harg, Real.exp_zero, mul_one] at hconv
  have hscaled := mul_le_mul_of_nonneg_left hconv hb.le
  rw [mul_add, ← mul_assoc, hcancel, mul_sub, mul_one, hcancel] at hscaled
  have hden : a * (1 - Real.exp (-b * v)) ≤ b * (1 - Real.exp (-a * v)) := by
    linarith only [hscaled]
  have gap {w : ℝ} (hw' : 0 < w) : 0 < 1 - Real.exp (-w * v) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hw') hv))
  rw [levyDensityDiff, sub_nonneg, levyDensity, levyDensity, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos hv (gap ha)) (mul_pos hv (gap hb))]
  calc
    _ = (Real.exp (-d * v) * v) * (a * (1 - Real.exp (-b * v))) := by ring
    _ ≤ (Real.exp (-d * v) * v) * (b * (1 - Real.exp (-a * v))) :=
      mul_le_mul_of_nonneg_left hden (mul_nonneg (Real.exp_pos _).le hv.le)
    _ = _ := by ring

/-- Moving up the positive diagonal preserves the strict sign at every scale. -/
theorem fractionalRace_neg_of_diagonal_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsrc : ∀ X > 0, fractionalRace a a X < 0) : ∀ X > 0, fractionalRace b b X < 0 :=
  fractionalRace_neg_of_levyDensityDiff_nonneg ha ha (ha.trans_le hab) (ha.trans_le hab)
    (d := 2) (by norm_num) (fun v hv ↦ levyDensityDiff_diagonal_nonneg ha hab hv 2) hsrc

/-- Diagonal membership propagates from `(a,a)` to `(b,b)` for `a ≤ b`. -/
theorem diagonal_mem_admissibleOrders_of_le {a b : ℝ} (hsrc : a ∈ admissibleOrders a) (hab : a ≤ b) :
    b ∈ admissibleOrders b := by
  have hb := hsrc.1.trans_le hab
  exact ⟨hb, fractionalRace_nonpos_of_levyDensityDiff_nonneg hsrc.1 hsrc.1 hb hb
    (d := 2) (by norm_num) (fun v hv ↦ levyDensityDiff_diagonal_nonneg hsrc.1 hab hv 2) hsrc.2⟩

/-- The base order one supplies the explicit admissible order `max 1 a` at every sharpness. -/
theorem max_one_mem_admissibleOrders_of_one_mem (hbase : 1 ∈ admissibleOrders 1)
    {a : ℝ} (ha : 0 < a) : max 1 a ∈ admissibleOrders a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h]
    exact admissibleOrders_subset_of_sharpness_le ha h hbase
  · rw [max_eq_right h]
    exact diagonal_mem_admissibleOrders_of_le hbase h

/-- Along the exponential slice, strict negativity at one sharpness gives the strict
all-scale sign at every smaller positive sharpness. -/
theorem expRace_neg_of_sharpness_le {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) (hle : a₂ ≤ a₁)
    (hsrc : ∀ X > 0, expRace a₁ X < 0) : ∀ X > 0, expRace a₂ X < 0 := by
  have hfrac : ∀ X > 0, fractionalRace a₁ 1 X < 0 := fun X hX ↦
    (fractionalRace_one_eq_expRace (ha₂.trans_le hle) hX).trans_lt (hsrc X hX)
  intro X hX
  rw [← fractionalRace_one_eq_expRace ha₂ hX]
  exact fractionalRace_neg_of_sharpness_le ha₂ hle one_pos hfrac X hX

/-- In the exponential notation of §2, a strictly negative base race propagates to
all sharpnesses at order `max 1 a`, and hence at every larger real order. -/
theorem fractionalRace_neg_of_expRace_one_neg (hbase : ∀ X > 0, expRace 1 X < 0)
    {a r : ℝ} (ha : 0 < a) (hr : max 1 a ≤ r) : ∀ X > 0, fractionalRace a r X < 0 := by
  have hfrac : ∀ X > 0, fractionalRace 1 1 X < 0 := fun X hX ↦
    (fractionalRace_one_eq_expRace one_pos hX).trans_lt (hbase X hX)
  apply fractionalRace_neg_of_order_le ha (one_pos.trans_le (le_max_left 1 a)) hr
  rcases le_total a 1 with h | h
  · rw [max_eq_left h]
    exact fractionalRace_neg_of_sharpness_le ha h one_pos hfrac
  · rw [max_eq_right h]
    exact fractionalRace_neg_of_diagonal_le one_pos h hfrac

/-- The closed, nonempty all-scale set is exactly the upper ray starting at its infimum. -/
theorem admissibleOrders_eq_Ici_allScaleOrder (hRH : RH4) {a : ℝ} (ha : 0 < a)
    (hn : (admissibleOrders a).Nonempty) : admissibleOrders a = Ici (allScaleOrder a) :=
  Subset.antisymm (fun _ hr ↦ allScaleOrder_le_of_admissible hr)
    (fun _ hr ↦ isUpperSet_admissibleOrders ha hr (allScaleOrder_mem hRH ha hn))

end Fujii
