import Fujii.SharpnessZeroCount

/-! At height 1127 the finite certificate can use the principal logarithm on the
whole upper half-edge. Its inputs are strict lower bounds on a uniform midpoint
grid and a one-unit interval for the archimedean phase divided by π. -/
noncomputable section
open Complex Set MeasureTheory
namespace Fujii.SharpnessZeroCount

attribute [local irreducible] DirichletCharacter.LFunction logDeriv

/-- The exact dyadic midpoints from left to right, including the first and last cells. -/
def topMidpoint (j : Fin 8192) : ℝ := 1/2 + 3*(2*(j.val:ℝ)+1)/32768

private lemma unit_cell {y : ℝ} (hy : y ∈ Icc (0:ℝ) 8192) :
    ∃ j : Fin 8192, (j.val:ℝ) ≤ y ∧ y ≤ (j.val:ℝ) + 1 := by
  rcases eq_or_lt_of_le hy.2 with h | h
  · exact ⟨⟨8191, by decide⟩, by norm_num [h], by norm_num [h]⟩
  · have base := Nat.floor_le hy.1
    have bound : ⌊y⌋₊ < 8192 := by exact_mod_cast base.trans_lt h
    exact ⟨⟨⌊y⌋₊, bound⟩, base, (Nat.lt_floor_add_one y).le⟩

/-- The analytic Lipschitz estimate loses at most `3/16` between a midpoint and
any point in its cell, including the right endpoint `2`. -/
theorem top_re_positive_of_midpoints
    (h : ∀ j : Fin 8192, 3/16 < (betaTop (topMidpoint j)).re) :
    ∀ x ∈ Icc (1/2:ℝ) 2, 0 < (betaTop x).re := by
  intro x hx
  let y := (x-1/2)*(16384/3)
  have hy : y ∈ Icc (0:ℝ) 8192 := ⟨by dsimp [y]; linarith only [hx.1], by dsimp [y]; linarith only [hx.2]⟩
  obtain ⟨j, hj0, hj1⟩ := unit_cell hy
  have hjbound : (j.val:ℝ) ≤ 8191 := by exact_mod_cast (show j.val ≤ 8191 by omega)
  have hjpos : 0 ≤ (j.val:ℝ) := by positivity
  have hm : topMidpoint j ∈ Icc (1/2:ℝ) 2 :=
    ⟨by unfold topMidpoint; linarith only [hjpos], by unfold topMidpoint; linarith only [hjbound]⟩
  have hd : |topMidpoint j - x| ≤ 3/32768 := by
    rw [abs_le]; dsimp only [topMidpoint,y] at *
    constructor <;> linarith only [hj0,hj1]
  have hprod := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2048)
  have he : ‖betaTop (topMidpoint j) - betaTop x‖ ≤ 3/16 :=
    (SharpnessTopEdge.horizontal_lipschitz hm hx).trans (by linarith only [hprod])
  have hre := (Complex.re_le_norm (betaTop (topMidpoint j) - betaTop x)).trans he
  rw [sub_re] at hre
  linarith only [h j, hre]

/-- A fixed logarithm along the whole top half-edge gives the argument at the critical
line itself. All corner terms from the right vertical edge cancel. -/
theorem count_mul_pi_of_positive_edge
    (h : ∀ x ∈ Icc (1/2:ℝ) 2, 0 < (betaTop x).re) :
    (betaZeroCount 0 1127:ℝ) * Real.pi = SharpnessZeroCatalog.betaTheta 1127 + (betaTop (1/2)).arg := by
  have hn (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) 2) : betaCompletion (vertical x 1127) ≠ 0 := by
    have hx' : 0 < (vertical x 1127).re := by
      simpa only [vertical_re] using (by norm_num : 0 < (1/2:ℝ)).trans_le hx.1
    rw [completion_factor hx']
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ne_zero_of_re_pos (h x hx))
  have hw : uIcc (2:ℝ) (1/2) = Icc (1/2:ℝ) 2 := uIcc_of_ge (by norm_num)
  have he : HIntegral completionSlope 2 (1/2) 1127 =
      edgeLog 1 (vertical (1/2) 1127) - edgeLog 1 (vertical 2 1127) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ edgeLog 1 (vertical x 1127))
      (f' := fun x ↦ completionSlope (vertical x 1127))
    · intro x hx
      rw [hw] at hx
      have hp : 0 < (vertical x 1127).re := by
        simpa only [vertical_re] using (by norm_num : 0 < (1/2:ℝ)).trans_le hx.1
      have hr : 0 < (chi4.LFunction (vertical x 1127) / (1:ℂ)).re := by rw [div_one]; exact h x hx
      have hf := edgeLog_deriv (s := vertical x 1127) hp hr
      have hl := (hasDerivAt_id' (x : ℂ)).add_const ((1127 : ℂ) * I)
      have hc := (hf.comp (x:ℂ) (h := fun z : ℂ ↦ z + (1127:ℂ)*I) hl).comp_ofReal
      simpa only [vertical, ofReal_ofNat, Function.comp_def, mul_one] using hc
    · apply slope_integrable_horizontal
      rwa [hw]
  have hcount := rectangle_count (T := 1127) (by norm_num) (strip_avoids_top hn)
  have hc : RectangleIntegral completionSlope (vertical (-1) 0) (vertical 2 1127) =
      (2 * (Real.pi:ℂ) * I) * (betaZeroCount 0 1127:ℂ) := by
    rw [← hcount, RectangleIntegral', smul_eq_mul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
  have him := congrArg Complex.im hc
  rw [folded_rectangle_im hn, right_vertical_phase, he] at him
  simp only [edgeLog, sub_im, add_im, div_one, Complex.log_im, completionLog_critical_im,
    mul_im, mul_re, show (2:ℂ).re = 2 by norm_num, show (2:ℂ).im = 0 by norm_num, ofReal_im, ofReal_re, I_re, I_im, natCast_re,
    natCast_im, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero] at him
  unfold betaTop
  linear_combination -him / 2

/-- Exact multiplicity count from the midpoint and archimedean enclosures. -/
theorem count_1000_of_positive_grid
    (h : ∀ j : Fin 8192, 3/16 < (betaTop (topMidpoint j)).re)
    (hθlo : (1999/2:ℝ) * Real.pi < SharpnessZeroCatalog.betaTheta 1127)
    (hθhi : SharpnessZeroCatalog.betaTheta 1127 < (2001/2:ℝ) * Real.pi) : betaZeroCount 0 1127 = 1000 := by
  have hp := top_re_positive_of_midpoints h
  have h0 := hp (1/2) ⟨le_rfl, by norm_num⟩
  have ha := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h0)
  have hb := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h0)
  have hc := count_mul_pi_of_positive_edge hp
  have hl : 999 < betaZeroCount 0 1127 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith only [hc,hθlo,ha] : (999:ℝ)*Real.pi < (betaZeroCount 0 1127:ℝ)*Real.pi) Real.pi_pos.le)
  have hu : betaZeroCount 0 1127 < 1001 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith only [hc,hθhi,hb] : (betaZeroCount 0 1127:ℝ)*Real.pi < (1001:ℝ)*Real.pi) Real.pi_pos.le)
  omega

end Fujii.SharpnessZeroCount
