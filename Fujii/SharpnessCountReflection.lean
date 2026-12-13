import Fujii.SharpnessCountSegments

/-! Fold the actual completed-beta rectangle by its two symmetries. The bottom edge is real,
and the upper-left half of the contour is determined by the upper-right half. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set MeasureTheory
open scoped ComplexConjugate
namespace Fujii.SharpnessZeroCount

attribute [local irreducible] DirichletCharacter.LFunction logDeriv

lemma slope_conj (s : ℂ) : completionSlope (conj s) = conj (completionSlope s) := by
  have e : (fun z ↦ conj (betaCompletion (conj z))) = betaCompletion :=
    funext (fun z ↦ by rw [completion_conj, Complex.conj_conj])
  have h := deriv_conj_conj' betaCompletion s
  rw [e] at h
  simp only [completionSlope, logDeriv_apply, h, completion_conj, map_div₀]

lemma slope_one_sub (s : ℂ) : completionSlope (1-s) = -completionSlope s := by
  have h := (completion_analytic (1-s)).differentiableAt.hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
  change HasDerivAt (fun z : ℂ ↦ betaCompletion (1-z)) (deriv betaCompletion (1-s) * (-1)) s at h
  rw [show (fun z : ℂ ↦ betaCompletion (1-z)) = betaCompletion from funext completion_reflected] at h
  simp only [completionSlope, logDeriv_apply, completion_reflected, h.deriv]; ring

lemma reflect_vertical (x t : ℝ) : vertical (1-x) t = 1 - conj (vertical x t) := by
  simp only [vertical, ofReal_sub, ofReal_one, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

lemma slope_mirror (x t : ℝ) : completionSlope (vertical (1-x) t) = -conj (completionSlope (vertical x t)) := by
  rw [reflect_vertical, slope_one_sub, slope_conj]

/-- From the certified right half alone, reflection clears the entire closed upper edge. -/
theorem full_edge_nonzero {T : ℝ} (h : ∀ x ∈ Icc (1/2:ℝ) 2, betaCompletion (vertical x T) ≠ 0) :
    ∀ x ∈ Icc (-1:ℝ) 2, betaCompletion (vertical x T) ≠ 0 := by
  intro x hx
  by_cases hh : 1/2 ≤ x
  · exact h x ⟨hh,hx.2⟩
  · have hn := h (1-x) ⟨by linarith, by linarith [hx.1]⟩
    rw [reflect_vertical, completion_reflected, completion_conj] at hn
    intro he; exact hn (by rw [he, map_zero])

lemma strip_avoids_top {T : ℝ} (h : ∀ x ∈ Icc (1/2:ℝ) 2, betaCompletion (vertical x T) ≠ 0) :
    ∀ ρ : StripZero, ρ.val.im ≠ T := by
  intro ρ ht
  have hs : vertical ρ.val.re T = ρ.val := by apply Complex.ext <;> simp [ht]
  exact full_edge_nonzero h ρ.val.re ⟨by linarith [ρ.property.1],by linarith [ρ.property.2.1]⟩
    ((betaCompletion_zero_iff _).mpr ⟨ρ,hs⟩)

private lemma bottom_real (a b : ℝ) : (HIntegral completionSlope a b 0).im = 0 := by
  have h (x : ℝ) : conj (completionSlope (vertical x 0)) = completionSlope (vertical x 0) := by
    rw [← slope_conj]; simp [vertical]
  have he : conj (HIntegral completionSlope a b 0) = HIntegral completionSlope a b 0 := by
    change conj (∫ x in a..b, completionSlope (vertical x 0)) = _
    rw [← intervalIntegral_conj]; exact intervalIntegral.integral_congr (fun x _ ↦ h x)
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi; linarith

private lemma left_horizontal (t : ℝ) : HIntegral completionSlope (-1) (1/2) t =
    -conj (HIntegral completionSlope (1/2) 2 t) := by
  let f := fun x ↦ completionSlope (vertical x t)
  have h := intervalIntegral.integral_comp_sub_left (a := (1/2:ℝ)) (b := 2) f 1
  norm_num only [show (1:ℝ)-2 = -1 by norm_num, show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  change (∫ x in (-1:ℝ)..1/2, f x) = -conj (∫ x in (1/2:ℝ)..2, f x)
  rw [← h, ← intervalIntegral_conj, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr (fun x _ ↦ slope_mirror x t)

private lemma left_vertical (T : ℝ) : VIntegral completionSlope (-1) 0 T = conj (VIntegral completionSlope 2 0 T) := by
  have h (t : ℝ) : completionSlope (vertical (-1) t) = -conj (completionSlope (vertical 2 t)) := by
    simpa only [show (1:ℝ)-2 = -1 by norm_num] using slope_mirror 2 t
  change I * (∫ t in (0:ℝ)..T, completionSlope (vertical (-1) t)) = conj (I * (∫ t in (0:ℝ)..T, completionSlope (vertical 2 t)))
  rw [map_mul, Complex.conj_I, ← intervalIntegral_conj]
  simp_rw [h, intervalIntegral.integral_neg]; ring

/-- The factor of two comes from folding the unnormalised counterclockwise contour. -/
theorem folded_rectangle_im {T : ℝ}
    (h : ∀ x ∈ Icc (1/2:ℝ) 2, betaCompletion (vertical x T) ≠ 0) :
    (RectangleIntegral completionSlope (vertical (-1) 0) (vertical 2 T)).im =
      2 * ((VIntegral completionSlope 2 0 T).im + (HIntegral completionSlope 2 (1/2) T).im) := by
  have hfull := full_edge_nonzero h
  have hl : ∀ x ∈ uIcc (-1:ℝ) (1/2), betaCompletion (vertical x T) ≠ 0 := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1/2)]; exact fun x hx ↦ hfull x ⟨hx.1,by linarith [hx.2]⟩
  have hr : ∀ x ∈ uIcc (1/2:ℝ) 2, betaCompletion (vertical x T) ≠ 0 := by
    rwa [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)]
  have ht : HIntegral completionSlope (-1) (1/2) T + HIntegral completionSlope (1/2) 2 T =
      HIntegral completionSlope (-1) 2 T := intervalIntegral.integral_add_adjacent_intervals
    (slope_integrable_horizontal hl) (slope_integrable_horizontal hr)
  rw [RectangleIntegral, vertical_re, vertical_im, vertical_re, vertical_im, ← ht, left_horizontal,
    left_vertical, HIntegral_symm (f := completionSlope) (x₁ := (2:ℝ)) (x₂ := (1/2:ℝ)) (y := T)]
  simp only [sub_im, add_im, Complex.neg_im, Complex.conj_im, bottom_real]; ring

/-- On the right vertical edge the logarithm is normalized at the positive real value `β(2)`. -/
theorem right_vertical_phase (T : ℝ) : (VIntegral completionSlope 2 0 T).im =
    (completionLog (vertical 2 T)).im + (chi4.LFunction (vertical 2 T)).arg := by
  have he : VIntegral completionSlope 2 0 T = edgeLog 1 (vertical 2 T) - edgeLog 1 (vertical 2 0) := by
    change I * (∫ t in (0:ℝ)..T, completionSlope (vertical 2 t)) = _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ edgeLog 1 (vertical 2 t))
    · intro t _
      have hf := edgeLog_deriv (c := 1) (s := vertical 2 t) (by norm_num) (by simpa using right_edge_re_pos t)
      have hl : HasDerivAt (fun z : ℂ ↦ (2:ℂ) + z * I) I (t:ℂ) := by
        simpa only [one_mul] using ((hasDerivAt_id' (t:ℂ)).mul_const I).const_add 2
      have hcomp := (hf.comp (t:ℂ) (h := fun z : ℂ ↦ 2 + z * I) hl).comp_ofReal
      simpa only [vertical, Complex.ofReal_ofNat, Function.comp_def, mul_comm I] using hcomp
    · apply Continuous.intervalIntegrable
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]; intro t
      exact (slope_analytic (betaCompletion_nonzero_right (s := vertical 2 t) (by norm_num))).continuousAt.comp
        (show ContinuousAt (vertical 2) t by unfold vertical; fun_prop)
  have h0 : (completionLog (vertical 2 0)).im = 0 := by
    simpa only [vertical, Complex.ofReal_zero, zero_mul, add_zero] using completionLog_real 2 (by norm_num)
  rw [he]; simp only [edgeLog, sub_im, add_im, Complex.log_im, div_one, right_base_arg, h0, sub_zero, zero_add]

end Fujii.SharpnessZeroCount
