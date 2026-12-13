import Fujii.WeightedHistory.Mellin
import Mathlib.Probability.Moments.ComplexMGF

/-! Positive measures for the signed, **log-weighted** historical prime sum. If its
positive part vanishes near zero, that part has Mellin moments at every real exponent;
no assertion about zeros is used. -/
noncomputable section
open Complex Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Fujii.WeightedHistory

private def partMeasure (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ((f t / t).toNNReal : ENNReal)

private lemma part_transform {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ t > 0, 0 ≤ f t)
    {s : ℂ} (h : MellinConvergent (fun t ↦ (f t : ℂ)) s) :
    s.re ∈ integrableExpSet Real.log (partMeasure f) ∧
      complexMGF Real.log (partMeasure f) s = mellin (fun t ↦ (f t : ℂ)) s := by
  let d (t : ℝ) := (f t / t).toNNReal
  have hd : Measurable d := (hf.div measurable_id).real_toNNReal
  have hi : (fun t : ℝ ↦ d t • exp (s * (Real.log t : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ (t:ℂ)^(s-1) • (f t:ℂ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    have htn := ofReal_ne_zero.mpr ht.ne'
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (hp t ht) ht.le),
      Complex.real_smul, smul_eq_mul, ofReal_div, cpow_sub _ _ htn, cpow_one, cpow_def_of_ne_zero htn,
      ← ofReal_log ht.le, mul_comm s, div_mul_eq_mul_div]; ring
  have hI : Integrable (fun t : ℝ ↦ exp (s * (Real.log t : ℂ))) (partMeasure f) :=
    (integrable_withDensity_iff_integrable_smul hd).mpr (h.congr hi.symm)
  exact ⟨hI.norm.congr (by simp [norm_exp]),
    (integral_withDensity_eq_integral_smul hd _).trans (integral_congr_ae hi)⟩

private lemma norm_mellinTerm (f : ℝ → ℝ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ)^(s-1) • (f t : ℂ)‖ = t^(s.re-1) * |f t| := by
  rw [smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_real, Real.norm_eq_abs]

private lemma mellin_mono {f g : ℝ → ℝ} {s z : ℂ} {C : ℝ} (hf : Measurable f)
    (h : MellinConvergent (fun t ↦ (g t : ℂ)) z)
    (hle : ∀ t > 0, t^(s.re-1) * |f t| ≤ C * (t^(z.re-1) * |g t|)) :
    MellinConvergent (fun t ↦ (f t : ℂ)) s := by
  apply (h.norm.const_mul C).mono' (by unfold MellinConvergent at *; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
  simpa only [norm_mellinTerm _ _ ht] using hle t ht

/-- An eventual sign yields an entire positive-part transform and one positive Landau
measure. Their difference, not either one by itself, is the signed prime transform. -/
theorem weighted_measures (hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), weightedSum t ≤ 0) :
    ∃ ν μ : Measure ℝ, (∀ x : ℝ, x ∈ integrableExpSet Real.log ν) ∧
      ∀ s : ℂ, 1 < s.re → s.re ∈ integrableExpSet Real.log μ ∧
        complexMGF Real.log ν s - complexMGF Real.log μ s = Gamma s ^ 2 * series s := by
  obtain ⟨δ, (hd : 0 < δ), hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  let P (t : ℝ) := max (weightedSum t) 0
  let N (t : ℝ) := max (-weightedSum t) 0
  have hP : Measurable P := weightedSum_measurable.max measurable_const
  have hN : Measurable N := weightedSum_measurable.neg.max measurable_const
  have ppos (t : ℝ) : 0 ≤ P t := le_max_right _ _
  have npos (t : ℝ) : 0 ≤ N t := le_max_right _ _
  have bp (t : ℝ) : |P t| ≤ |weightedSum t| := by rw [abs_of_nonneg (ppos _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have bn (t : ℝ) : |N t| ≤ |weightedSum t| := by rw [abs_of_nonneg (npos _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hp (s : ℂ) : MellinConvergent (fun t ↦ (P t : ℂ)) s := by
    let b := max 2 s.re
    have hb : 1 < b := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_left _ _)
    refine mellin_mono (C := δ^(s.re-b)) hP (weightedSum_hasMellin (s := (b:ℂ)) hb).1 ?_
    intro t ht
    change t^(s.re-1) * |P t| ≤ δ^(s.re-b) * (t^(b-1) * |weightedSum t|)
    by_cases h : t < δ
    · have ht₀ : P t = 0 := max_eq_right (hδ ⟨ht,h⟩)
      rw [ht₀, abs_zero, mul_zero]; positivity
    · have h₁ : t^(s.re-b) ≤ δ^(s.re-b) := Real.rpow_le_rpow_of_nonpos hd (le_of_not_gt h)
          (sub_nonpos.mpr (le_max_right _ _))
      rw [show s.re-1 = (s.re-b)+(b-1) by ring, Real.rpow_add ht, mul_assoc]
      exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left (bp _) (by positivity)) (by positivity) (by positivity)
  have hn (s : ℂ) (hs : 1 < s.re) : MellinConvergent (fun t ↦ (N t : ℂ)) s := by
    refine mellin_mono (C := 1) hN (weightedSum_hasMellin hs).1 ?_
    intro t ht; rw [one_mul]; exact mul_le_mul_of_nonneg_left (bn t) (by positivity)
  refine ⟨partMeasure P, partMeasure N, fun x ↦ (part_transform hP (fun t _ ↦ ppos t) (hp (x:ℂ))).1,
    fun s hs ↦ ?_⟩
  have h₁ := part_transform hP (fun t _ ↦ ppos t) (hp s)
  have h₂ := part_transform hN (fun t _ ↦ npos t) (hn s hs)
  refine ⟨h₂.1, ?_⟩
  rw [h₁.2, h₂.2, ← (hasMellin_sub (hp s) (hn s hs)).2]
  have he : (fun t ↦ (P t : ℂ) - (N t : ℂ)) = fun t ↦ (weightedSum t : ℂ) := by
    funext t; rw [← ofReal_sub]; congr 1
    dsimp [P,N]; cases le_total (weightedSum t) 0 with
    | inl h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    | inr h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  rw [he]; exact (weightedSum_hasMellin hs).2

end Fujii.WeightedHistory
