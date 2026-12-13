import Fujii.TangencyQuadratureBudget

/-! # Integration of the two-sided Mellin error envelope -/

noncomputable section
open MeasureTheory Set Filter
namespace Fujii.Tangency.Quadrature

/-- Integrability on both halves of the frequency axis follows from evenness. -/
theorem integrable_density_abs (m : ℝ) : Integrable (fun t : ℝ ↦ density m |t|) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ density m |t|) (Ioi 0) := by
    refine (integrableOn_congr_fun (g := density m) ?_ measurableSet_Ioi).mpr (integrableOn_density m 0)
    intro t ht
    simp only [abs_of_pos (show 0 < t from ht)]
  have hneg : IntegrableOn (fun t : ℝ ↦ density m |t|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let emb : MeasurableEmbedding (fun t : ℝ ↦ -t) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [emb.integrableOn_map_iff]
    simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero] using
      ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hpos)
  rw [← integrableOn_univ, ← (Iic_union_Ioi : Iic (0:ℝ) ∪ Ioi 0 = univ), integrableOn_union]
  exact ⟨hneg, hpos⟩

/-- Bound a full complex frequency integral by twice its positive half-line envelope. -/
theorem norm_integral_le_twice_moment {f : ℝ → ℂ} {C m : ℝ}
    (h : ∀ t, ‖f t‖ ≤ C * density m |t|) : ‖∫ t, f t‖ ≤ 2 * (C * moment m 0) := by
  have hh := norm_integral_le_of_norm_le ((integrable_density_abs m).const_mul C)
    (Filter.Eventually.of_forall h)
  rw [integral_const_mul, integral_comp_abs, integral_density] at hh
  linarith only [hh]

/-- At Mellin normalization the two half-lines contribute `1/π` times the envelope. -/
theorem norm_normalized_integral_le_moment {f : ℝ → ℂ} {C m : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, ‖f t‖ ≤ C * density m |t|) :
    ‖(1 / (2 * Real.pi) : ℝ) • (∫ t, f t)‖ ≤ C * moment m 0 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1 / (2 * Real.pi)) * (2 * (C * moment m 0)) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_twice_moment h) (by positivity)
    _ = (C * moment m 0) / Real.pi := by ring
    _ ≤ _ := div_le_self (mul_nonneg hC (moment_nonneg ..)) (by linarith [Real.pi_gt_three])

end Fujii.Tangency.Quadrature
