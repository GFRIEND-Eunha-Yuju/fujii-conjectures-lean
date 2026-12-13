import Fujii.LevyMultiplier

/-! Bounds and first compensated moment for the jump density in Theorem 3.3. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Fujii.FifthOrder

def jump (u : ℝ) : ℝ :=
  (1 / (5 * (1 - Real.exp (-u))) - Real.exp (-2*u) / (1 - Real.exp (-5*u))) / u

lemma measurable_jump : Measurable jump := by unfold jump; fun_prop

private lemma log_enclosure {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    v+v^3/3 ≤ (Real.log (1+v)-Real.log (1-v))/2 ∧
    (Real.log (1+v)-Real.log (1-v))/2 ≤ v/(1-v^2) := by
  let g := fun x : ℝ => (Real.log (1+x) - Real.log (1-x))/2
  have hd (x : ℝ) (hx : x ∈ Icc 0 v) : HasDerivAt g (1/(1-x^2)) x := by
    have h₁ : 0 < 1+x := by linarith [hx.1]
    have h₂ : 0 < 1-x := by linarith [hx.2]
    have hs : 0 < 1-x^2 := by nlinarith [mul_pos h₁ h₂]
    convert ((((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log h₁.ne').sub
      (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log h₂.ne')).div_const 2 using 1
    · rfl
    change _ = ((0+1)/(1+x) - (0-1)/(1-x))/2
    field_simp; ring
  have increasing {f : ℝ → ℝ} {f' : ℝ → ℝ}
      (h : ∀ x ∈ Icc 0 v, HasDerivAt f (f' x) x) (hp : ∀ x ∈ Icc 0 v, 0 ≤ f' x) : f 0 ≤ f v :=
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 v) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (h x (interior_subset hx)).deriv.symm ▸ hp x (interior_subset hx)))
      (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  have hs (x : ℝ) (hx : x ∈ Icc 0 v) : 0 < 1-x^2 := by
    nlinarith [mul_pos (show 0 < 1+x by linarith [hx.1]) (show 0 < 1-x by linarith [hx.2])]
  have h₁ := increasing (f := fun x => g x - (x+x^3/3)) (f' := fun x => 1/(1-x^2) - (1+x^2))
    (fun x hx => by
      convert (hd x hx).sub ((hasDerivAt_id x).add (((hasDerivAt_id x).pow 3).div_const 3)) using 1
      · rfl
      change _ = 1/(1-x^2) - (1+(3:ℝ)*x^2*1/3); ring)
    (fun x hx => by rw [sub_nonneg, le_div_iff₀ (hs x hx)]; nlinarith [sq_nonneg (x^2)])
  have h₂ := increasing (f := fun x => x/(1-x^2) - g x) (f' := fun x => (1+x^2)/(1-x^2)^2 - 1/(1-x^2))
    (fun x hx => by
      convert ((hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)) (hs x hx).ne').sub (hd x hx) using 1
      · rfl
      change _ = (1 * (1-x^2) - x*(0-((2:ℝ)*x^1*1)))/(1-x^2)^2 - _; ring)
    (fun x hx => by rw [sub_nonneg, div_le_div_iff₀ (hs x hx) (sq_pos_of_pos (hs x hx))]; nlinarith [mul_nonneg (sq_nonneg x) (hs x hx).le])
  dsimp [g] at h₁ h₂; simp only [add_zero, sub_zero, Real.log_one, zero_div, zero_pow (by decide : 3 ≠ 0)] at h₁ h₂
  constructor <;> linarith

private lemma exp_neg_multiple (n : ℕ) (u : ℝ) : Real.exp (-(n:ℝ)*u) = Real.exp (-u)^n := by rw [neg_mul, ← mul_neg, Real.exp_nat_mul]

/-- The density is positive and globally bounded. For the first jump we also need a lower bound. -/
theorem jump_bounds {u : ℝ} (hu : 0 < u) :
    0 < jump u ∧ jump u ≤ 7/32 ∧ (u ≤ 1/2 → 1/5 ≤ jump u) := by
  let w := Real.exp (-u)
  let v := (1-w)/(1+w)
  have hw : 0 < w := Real.exp_pos _
  have hw' : w < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv : 0 < v := div_pos (by linarith) (by linarith)
  have hv' : v < 1 := (div_lt_iff₀ (by linarith : 0 < 1+w)).mpr (by linarith)
  have e : w = (1-v)/(1+v) := by dsimp [v]; field_simp; ring
  have logs : (Real.log (1+v)-Real.log (1-v))/2 = u/2 := by
    rw [← neg_sub (Real.log (1-v)), ← Real.log_div (by linarith) (by linarith), ← e]
    simp [w]
  obtain ⟨hlo,hhi⟩ := log_enclosure hv.le hv'; rw [logs] at hlo hhi
  let D := 5+10*v^2+v^4
  have hD : 0 < D := by dsimp [D]; positivity
  have hv2 : 0 < 1-v^2 := by nlinarith [mul_pos (show 0 < 1+v by linarith) (show 0 < 1-v by linarith)]
  have hq : jump u = (2*v*(5-v^2)*(1+v))/(5*u*D) := by
    unfold jump
    rw [show Real.exp (-2*u) = w^2 from exp_neg_multiple 2 u, show Real.exp (-5*u) = w^5 from exp_neg_multiple 5 u]
    change (1/(5*(1-w)) - w^2/(1-w^5))/u = _
    have hw5 : w^5 < 1 := pow_lt_one₀ hw.le hw' (by decide)
    field_simp [hu.ne', (show 1-w ≠ 0 by linarith), (show 1-w^5 ≠ 0 by linarith), hD.ne']
    dsimp only [D]; rw [e]; field_simp [show 1+v ≠ 0 by linarith]; ring
  rw [hq]; have hden : 0 < 5*u*D := by positivity
  refine ⟨div_pos (mul_pos (mul_pos (by positivity) (by linarith : 0 < 5-v^2)) (by linarith)) hden, ?_, ?_⟩
  · rw [div_le_iff₀ hden]
    have hp : 0 ≤ 45-480*v+1321*v^2 := by nlinarith [sq_nonneg (1321*v-240)]
    calc _ ≤ (7/32)*(5*(2*(v+v^3/3))*D) := by
           dsimp only [D]; nlinarith [mul_nonneg hv.le hp, pow_nonneg hv.le 4, pow_nonneg hv.le 5, pow_nonneg hv.le 7]
         _ ≤ _ := by gcongr; linarith
  · intro hu'; rw [le_div_iff₀ hden]
    have hv4 : v ≤ 1/4 := by linarith [pow_nonneg hv.le 3]
    have hv24 : v^2 ≤ 1/16 := by nlinarith [mul_nonneg (show 0 ≤ 1/4-v by linarith) (show 0 ≤ 1/4+v by linarith)]
    have hp : 0 ≤ v*(5-16*v-6*v^2+v^4) := mul_nonneg hv.le (by linarith [pow_nonneg hv.le 4])
    calc _ ≤ (1/5) * (5*(2*(v/(1-v^2)))*D) := by gcongr; linarith
         _ ≤ _ := by
           rw [show (1/5:ℝ)*(5*(2*(v/(1-v^2)))*D) = (2*v*D)/(1-v^2) by ring, div_le_iff₀ hv2]
           dsimp only [D]; nlinarith [mul_nonneg hv.le hp]

lemma int_decay_jump {c : ℝ} (hc : 0 < c) : IntegrableOn (fun u => Real.exp (-c*u) * jump u) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mul_const (7/32:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; exact (by fun_prop : Measurable (fun u : ℝ => Real.exp (-c*u))).mul measurable_jump)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (jump_bounds hu).1)]
  exact mul_le_mul_of_nonneg_left (jump_bounds hu).2.1 (Real.exp_pos _).le

end Fujii.FifthOrder
