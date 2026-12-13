import Fujii.SharpnessTenEuler

/-! # Two-row Gamma comparison at sharpness ten
Keep the initial Euler factor and twenty further factors. The rational quartic below
minorizes their finite product on the full nonnegative ray. No sampling of ordinates
or assumptions about the zeros are used. -/
noncomputable section
open Complex Finset
namespace Fujii.TenProgress.TwoRows

private def q (x : ℝ) := 1 + 0.014837*x + 0.000065168*x^2 +
  0.00000013192*x^3 + 0.00000000014948*x^4

set_option maxHeartbeats 4000000 in
private theorem quartic_le_prod {x : ℝ} (hx : 0 ≤ x) :
    q x ≤ ∏ j ∈ range 20, (1 + x / (10*((j : ℝ)+1) + 1/2)^2) := by
  norm_num [q, Finset.prod_range_succ]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem quartic_two_rows {x : ℝ} (hx : 0 ≤ x) :
    (1/4 + x) * (812.25 + x)^2 ≤ 4 * (3.25 * 812)^2 * q x := by
  have h₃ := mul_nonneg (by linarith : 0 ≤ x + 274) (sq_nonneg (x-137))
  have h₄ := mul_nonneg (by nlinarith only [hx,sq_nonneg x] : 0 ≤ x^2 + 274*x + 56307)
    (sq_nonneg (x-137))
  unfold q
  nlinarith only [hx, h₃, h₄, sq_nonneg (x-141)]

/-- A positive difference of Lorentzians, not the sum of their absolute values. -/
theorem gammaRatio_ten_two_rows (t : ℝ) : gammaRatio 10 (1/2) t ≤
    3.25 * (1 / (1/4 + t^2) - 1 / (812.25 + t^2)) := by
  let z := vertical (1/2) t / (10 : ℂ)
  have hre : z.re = (1/2 : ℝ)/10 := by norm_num [z, vertical, Complex.div_re]
  have him : z.im = t/10 := by norm_num [z, vertical, Complex.div_im]
  have he := gamma_ratio_sq_mul_euler_factors_le_one (z := z) (by rw [hre]; norm_num) 21
  have hf (k : ℕ) : (z.im / (z.re + k))^2 = t^2 / (10*(k:ℝ)+1/2)^2 := by
    rw [hre, him, div_pow]
    have hk : (0 : ℝ) ≤ k := by positivity
    field_simp; ring
  have hratio : ‖Complex.Gamma z‖ / Real.Gamma z.re = gammaRatio 10 (1/2) t := by
    simp only [hre, gammaRatio]; norm_num [z]
  simp_rw [hf] at he
  rw [hratio, show 21 = 20 + 1 by decide, prod_range_succ'] at he
  simp only [Nat.cast_add_one, Nat.cast_zero, mul_zero, zero_add] at he
  let D : ℝ := 1/4 + t^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hfirst : 1 + t^2 / (1/2:ℝ)^2 = 4 * D := by dsimp [D]; ring
  rw [hfirst] at he
  have hf' := quartic_le_prod (sq_nonneg t)
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf' (by positivity : 0 ≤ 4*D))
    (sq_nonneg (gammaRatio 10 (1/2) t))
  let B : ℝ := 812.25 + t^2
  have hB : 0 < B := by dsimp [B]; positivity
  let g := gammaRatio 10 (1/2) t
  have hq : D * B^2 ≤ 4*(3.25*812)^2*q (t^2) := quartic_two_rows (sq_nonneg _)
  have hsq : (g*(D*B))^2 ≤ (3.25*812)^2 := calc
    _ = (g^2 * D) * (D*B^2) := by ring
    _ ≤ (g^2 * D) * (4*(3.25*812)^2*q (t^2)) :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg _) hD.le)
    _ = (g^2*(q (t^2)*(4*D))) * (3.25*812)^2 := by ring
    _ ≤ 1 * (3.25*812)^2 := mul_le_mul_of_nonneg_right (hb.trans he) (sq_nonneg _)
    _ = _ := one_mul _
  calc g ≤ (3.25*812)/(D*B) := (le_div_iff₀ (mul_pos hD hB)).2
         ((le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_pos (by norm_num))))
       _ = 3.25*(1/D - 1/B) := by field_simp [hD.ne',hB.ne']; dsimp only [D,B]; ring

end Fujii.TenProgress.TwoRows
