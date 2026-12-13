import Fujii.SharpnessHardySignsBudget
import Fujii.SharpnessHardySignsWeights

/-! Identification of the checked Gaussian integer sum with the flat Euler approximation. -/
open Finset Complex Fujii.SharpnessBetaEuler
namespace Fujii.SharpnessHardySigns

private theorem point_plus' (a b : Gaussian) (d : ℤ) :
    point (plus a b) d = point a d + point b d := by
  apply Complex.ext <;> simp [point, plus, add_div]

private theorem point_sweep (f : ℕ → Node → Gaussian) (rows : List Node) (a : ℕ) (U : ℤ) :
    point (sweep f a rows) U = ∑ k ∈ range rows.length, point (f (a+k) (rows.getD k default)) U := by
  induction rows generalizing a with
  | nil => simp [sweep, point]; rfl
  | cons h t ih =>
    rw [sweep, point_plus', ih, List.length_cons, sum_range_succ']
    simp [List.getD, add_comm]
    apply sum_congr rfl
    intro k _
    rw [show k + (a + 1) = a + (k + 1) by omega]

private theorem point_weighted (c : Params) (w : ℤ) (z : Gaussian) :
    point (scaleGaussian w z) (totalDen c) = (((w:ℝ)/2^c.j:ℝ):ℂ) * point z c.scale := by
  apply Complex.ext <;> simp only [point, scaleGaussian, totalDen, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] <;> ring

/-- Each weight used by the integer numerator is the coefficient of the same signed odd power. -/
theorem point_numerator_eq_flatSum (c : Params) (rows : List Node) (p d : ℤ)
    (hlen : rows.length = c.m+c.j) (hall : allFrom (nodeCheck c) 0 rows = true) :
    point (numerator c rows p d) (totalDen c) =
      flatSum c.m c.j (fun n ↦ point (signedAt c p d n (rows.getD n default)) c.scale) := by
  have hw (k : ℕ) (hk : k < c.m + c.j) : (rows.getD k default).weight = weightAt c k := by
    have h := allFrom_get c hall k (hlen.symm ▸ hk)
    simp only [zero_add, nodeCheck, decide_eq_true_eq] at h
    exact h.2.2.2.2
  rw [numerator, point_sweep, hlen, sum_range_add, flatSum]
  simp only [zero_add, point_weighted]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    have h := mem_range.mp hk
    rw [hw k (by omega), weightAt_prefix c h, Int.cast_pow, Int.cast_ofNat,
      div_self (pow_ne_zero _ (by norm_num)), ofReal_one, one_mul]
  · refine sum_congr rfl fun k hk ↦ ?_
    have h := mem_range.mp hk
    rw [hw _ (by omega), weightAt_tail c h.le, Int.cast_natCast, tailWeight]

theorem norm_sub_numerator (c : Params) (H : Good c) (rows : List Node)
    (hlen : rows.length = c.m+c.j) (hall : allFrom (nodeCheck c) 0 rows = true)
    {p d : ℤ} (hd : 0 < d) (ht : |(p:ℝ)/d| ≤ 1127) {R : ℝ}
    (hR : ‖chi4.LFunction (vertical (1/2) ((p:ℝ)/d)) - flatApprox (vertical (1/2) ((p:ℝ)/d)) c.m c.j‖ ≤ R) :
    ‖chi4.LFunction (vertical (1/2) ((p:ℝ)/d)) - point (numerator c rows p d) (totalDen c)‖ ≤
      R + ((c.m+c.j:ℕ):ℝ)*eps c.termBits := by
  rw [point_numerator_eq_flatSum c rows p d hlen hall]
  apply beta_enclosure_of_terms _ _ _ _ hR
  intro k hk
  have hc := allFrom_get c hall k (hlen.symm ▸ hk)
  rw [zero_add] at hc
  exact checked_term c H hc hd ht

private theorem inside_disk {D U : ℤ} (hU : 0 < U) (v center : Gaussian)
    (h : inside D U v center = true) : ‖((D:ℝ):ℂ)*point v U - point center 1‖ ≤ 3/2 := by
  simp only [inside, decide_eq_true_eq] at h
  have hpos : (0:ℝ) < U := by exact_mod_cast hU
  have hr : 2*(|(D:ℝ)*v.1-U*center.1| + |(D:ℝ)*v.2-U*center.2|) ≤ 3*U := by exact_mod_cast h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    point, Int.cast_one, div_one]
  have coord (x y : ℝ) : (D:ℝ)*(x/U)-y = (D*x-U*y)/U := by field_simp <;> ring
  rw [coord, coord, abs_div, abs_div, abs_of_pos hpos, ← add_div, div_le_iff₀ hpos]
  linarith only [hr]

/-- Certified Euler truncation, rounded signed powers, and the integer disk check at one endpoint. -/
theorem disk_of_endpointCheck (c : Params) (H : Good c) (rows : List Node)
    (hlen : rows.length = c.m+c.j) (hall : allFrom (nodeCheck c) 0 rows = true)
    {p d : ℤ} (hd : 0 < d) (ht : |(p:ℝ)/d| ≤ 1127) {R : ℝ}
    (hR : ‖chi4.LFunction (vertical (1/2) ((p:ℝ)/d)) - flatApprox (vertical (1/2) ((p:ℝ)/d)) c.m c.j‖ ≤ R)
    (hbudget : (256*(d:ℝ))*(R + ((c.m+c.j:ℕ):ℝ)*eps c.termBits) ≤ 1/2)
    {center : Gaussian} (hc : endpointCheck c rows p d center = true) :
    ‖((256*(d:ℝ):ℝ):ℂ)*chi4.LFunction (vertical (1/2) ((p:ℝ)/d)) - point center 1‖ ≤ 2 := by
  let z := point (numerator c rows p d) (totalDen c)
  let D : ℝ := 256*d
  have hD : 0 < D := mul_pos (by norm_num) (by exact_mod_cast hd)
  have hU : 0 < totalDen c := mul_pos (by positivity) (scale_pos c)
  have hv := norm_sub_numerator c H rows hlen hall hd ht hR
  have hs : ‖(D:ℂ)*z-point center 1‖ ≤ 3/2 := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using inside_disk hU _ center hc
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((D:ℂ)*z) _).trans
  change ‖(D:ℂ)*_-(D:ℂ)*z‖ + _ ≤ _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  have he := (mul_le_mul_of_nonneg_left hv hD.le).trans hbudget
  linarith only [he, hs]

end Fujii.SharpnessHardySigns
