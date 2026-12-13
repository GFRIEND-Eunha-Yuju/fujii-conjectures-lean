import Fujii.TangencyBlockInterpolation
import Fujii.TangencyMellin

/-! Finite analytic enclosures for the normalized logarithm of Gamma on the retained
`t = j / 16` mesh. Real factorials fix the branch of the interpolated function. -/

noncomputable section
open Finset Complex Metric Set
open scoped BigOperators Real
namespace Fujii.Tangency.BlockGamma

/-- The samples on the positive real axis have a real logarithm, including their phase. -/
theorem logGamma_nat_sample (n : ℕ) :
    logGamma ((n : ℂ) + 1) = (Real.log (n.factorial : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    logGamma_real (by positivity), Real.Gamma_nat_eq_factorial]

/-- Recurrence for the normalized branch throughout the right half-plane. -/
theorem logGamma_add_one {z : ℂ} (hz : z ∈ rightHalfPlane) :
    logGamma (z + 1) = logGamma z + Complex.log z := by
  let f := fun u : ℂ => logGamma (u+1)
  let g := fun u : ℂ => logGamma u + Complex.log u
  have hshift (u : ℂ) (hu : u ∈ rightHalfPlane) : u + 1 ∈ rightHalfPlane := by
    change 0 < u.re at hu; change 0 < (u+1).re; simp only [add_re, one_re]; linarith
  have hconv : Convex ℝ rightHalfPlane := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0
  have hf : ContinuousOn f rightHalfPlane := continuousOn_logGamma.comp
    (continuousOn_id.add continuousOn_const) hshift
  have hg : ContinuousOn g rightHalfPlane := continuousOn_logGamma.add
    (fun u hu => (continuousAt_clog (Or.inl hu)).continuousWithinAt)
  apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hconv.isPreconnected hf hg
    (a := 1) _ (by norm_num [rightHalfPlane]) _ hz
  · intro u hu
    apply Subtype.ext
    change Complex.exp (logGamma (u+1)) = Complex.exp (logGamma u + Complex.log u)
    have hne := Complex.ne_zero_of_re_pos hu
    rw [Complex.exp_add, exp_logGamma hu, exp_logGamma (hshift u hu), Complex.exp_log hne,
      Complex.Gamma_add_one u hne, mul_comm]
  · simpa [f, g] using logGamma_nat_sample 1

/-- A finite shift uses the principal logarithm of each separate factor. -/
theorem logGamma_add_nat {z : ℂ} (hz : z ∈ rightHalfPlane) (N : ℕ) :
    logGamma (z + N) = logGamma z + ∑ k ∈ range N, Complex.log (z+k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hp : z + (n:ℂ) ∈ rightHalfPlane := by
      change 0 < z.re at hz; change 0 < (z+n).re; simp only [add_re, natCast_re]; positivity
    rw [Nat.cast_succ, ← add_assoc, logGamma_add_one hp, ih, sum_range_succ, add_assoc]

/-- Interpolation at the 256 odd integers from 1793 through 2303. -/
def anchor (i : ℕ) : ℂ := (1792 + 2*i : ℕ) + (1:ℂ)

/-- Elementary center of the enclosure of `logGamma (vertical 3 t)`. -/
def approximation (t : ℝ) : ℂ :=
  (∑ i ∈ range 256, lagrangeCoeff (range 256) anchor i (vertical 2049 t) *
    (Real.log ((1792 + 2*i).factorial : ℝ) : ℂ)) -
  ∑ k ∈ range 2046, Complex.log (vertical 3 t + k)

private theorem anchor_injective : Function.Injective anchor := by
  intro i j h
  have e := congrArg Complex.re h
  simp [anchor] at e
  exact_mod_cast e

private theorem anchor_radius {i : ℕ} (hi : i ∈ range 256) : dist (anchor i) 2049 ≤ 256 := by
  replace hi := mem_range.mp hi
  have hk : (i:ℝ) < 256 := by exact_mod_cast hi
  have he : anchor i - 2049 = (((1792 + 2 * (i:ℝ) + 1 - 2049) : ℝ) : ℂ) := by
    simp [anchor]
  rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i], by linarith⟩

private theorem height_radius (t : ℝ) : dist (vertical 2049 t) 2049 = |t| := by
  simp [vertical, dist_eq_norm, Real.norm_eq_abs]

/-- Uniform bound on a single interpolation coefficient, for error propagation in the
rational evaluator. The distance between different positive integer anchors is at least 1. -/
theorem norm_lagrangeCoeff_le {i : ℕ} (hi : i ∈ range 256) {t : ℝ} (ht : |t| ≤ 512) :
    ‖lagrangeCoeff (range 256) anchor i (vertical 2049 t)‖ ≤ (1024:ℝ)^255 := by
  rw [lagrangeCoeff_eq_prod, norm_prod]
  have hterm (k : ℕ) (hk : k ∈ (range 256).erase i) :
      ‖(vertical 2049 t - anchor k) / (anchor i - anchor k)‖ ≤ 1024 := by
    obtain ⟨hne,hk'⟩ := mem_erase.mp hk
    have hnum := dist_triangle (vertical 2049 t) (2049:ℂ) (anchor k)
    rw [height_radius, dist_comm (2049:ℂ) (anchor k), dist_eq_norm (vertical 2049 t) (anchor k)] at hnum
    have hden : 1 ≤ ‖anchor i - anchor k‖ := by
      apply le_trans _ (Complex.abs_re_le_norm _)
      simp only [anchor, sub_re, add_re, natCast_re, one_re]
      push_cast
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : (k:ℝ)+1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h' : (i:ℝ)+1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖anchor i - anchor k‖)]
    linarith [anchor_radius hk']
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm).trans_eq (by
    simp only [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range])

private theorem disk_re {w : ℂ} (hw : w ∈ closedBall (2049:ℂ) 2048) : 1 ≤ w.re := by
  have h : ‖w-2049‖ ≤ 2048 := by simpa only [mem_closedBall, dist_eq_norm] using hw
  have hl := (abs_le.mp ((Complex.abs_re_le_norm (w-2049)).trans h)).1
  norm_num at hl
  linarith

private theorem sphere_bound {w : ℂ} (hw : w ∈ sphere (2049:ℂ) 2048) :
    ‖logGamma w‖ ≤ 2^25 := by
  have hdist := mem_sphere.mp hw
  have hu := dist_triangle w (2049:ℂ) 1
  rw [hdist, dist_eq_norm, dist_eq_norm] at hu
  norm_num at hu
  have h := norm_logGamma_le (disk_re (sphere_subset_closedBall hw))
  calc
    ‖logGamma w‖ ≤ ‖w-1‖ + ‖w-1‖^2 := h
    _ ≤ 4096 + 4096^2 := by gcongr
    _ ≤ 2^25 := by norm_num

/-- Uniform absolute complex error on the entire retained height interval. -/
theorem norm_logGamma_sub_approximation_le {t : ℝ} (ht : |t| ≤ 512) :
    ‖logGamma (vertical 3 t) - approximation t‖ ≤ 1 / (2:ℝ)^280 := by
  let z := vertical 2049 t
  have hz : dist z 2049 ≤ 512 := (height_radius t).le.trans ht
  have ha {i : ℕ} (hi : i ∈ range 256) : anchor i ∈ ball (2049:ℂ) 2048 :=
    mem_ball.mpr ((anchor_radius hi).trans_lt (by norm_num))
  have hf : DifferentiableOn ℂ logGamma (closedBall (2049:ℂ) 2048) := fun w hw =>
    (differentiableAt_logGamma (lt_of_lt_of_le zero_lt_one (disk_re hw))).differentiableWithinAt
  have herr := interpolation_remainder (a := anchor) hf (mem_ball.mpr (hz.trans_lt (by norm_num)))
    (s := range 256) (by simp) anchor_injective.injOn (fun _ hi => ha hi)
  have hpoint (w : ℂ) (hw : w ∈ sphere (2049:ℂ) 2048) :
      ‖(w-z)⁻¹ * logGamma w * ∏ i ∈ range 256, (z-anchor i)/(w-anchor i)‖ ≤
        (2^25 / 1536) * (3/7 : ℝ)^256 := by
    have hdw := mem_sphere.mp hw
    have hden : 1536 ≤ ‖w-z‖ := by
      have h := dist_triangle w z 2049
      rw [hdw, dist_eq_norm w z] at h
      linarith
    have hfrac (i : ℕ) (hi : i ∈ range 256) : ‖(z-anchor i)/(w-anchor i)‖ ≤ 3/7 := by
      have hi' := anchor_radius hi
      have h1 := dist_triangle z (2049:ℂ) (anchor i)
      rw [dist_comm (2049:ℂ) (anchor i), dist_eq_norm z (anchor i)] at h1
      have h2 := dist_triangle w (anchor i) 2049
      rw [hdw, dist_eq_norm w (anchor i)] at h2
      rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖w-anchor i‖)]
      linarith
    have hp : (∏ i ∈ range 256, ‖(z-anchor i)/(w-anchor i)‖) ≤ (3/7:ℝ)^256 :=
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfrac).trans_eq (by simp only [Finset.prod_const, Finset.card_range])
    rw [norm_mul, norm_mul, norm_inv, norm_prod]
    have hinv : ‖w-z‖⁻¹ ≤ (1536:ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
    calc
      _ ≤ (1536:ℝ)⁻¹ * 2^25 * (3/7:ℝ)^256 := by gcongr; exact sphere_bound hw
      _ = _ := by ring
  have hnorm := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num) hpoint
  rw [← herr] at hnorm
  have hshift := logGamma_add_nat (z := vertical 3 t) (by norm_num [rightHalfPlane]) 2046
  have he : vertical 3 t + (2046 : ℕ) = z := by simp [z, vertical]; ring
  rw [he] at hshift
  simp_rw [anchor, logGamma_nat_sample] at hnorm
  unfold approximation
  have hdiff : logGamma (vertical 3 t) - ((∑ i ∈ range 256,
      lagrangeCoeff (range 256) anchor i z * (Real.log ((1792 + 2*i).factorial : ℝ) : ℂ)) -
      ∑ k ∈ range 2046, Complex.log (vertical 3 t + k)) =
      logGamma z - ∑ i ∈ range 256,
        lagrangeCoeff (range 256) anchor i z * (Real.log ((1792 + 2*i).factorial : ℝ) : ℂ) := by
    rw [hshift]; ring
  rw [hdiff]
  apply hnorm.trans
  rw [le_div_iff₀ (by positivity)]
  rw [show 280 = 140 * 2 by decide, pow_mul]
  norm_num

/-- Node API with the same natural index and denominator as `Certificate.block`. -/
theorem retained_node (j : ℕ) (hj : j < 8193) :
    ‖logGamma (vertical 3 ((j:ℝ)/16)) - approximation ((j:ℝ)/16)‖ ≤ 1 / (2:ℝ)^280 := by
  apply norm_logGamma_sub_approximation_le
  rw [abs_of_nonneg (by positivity)]
  have h : (j:ℝ) ≤ 8192 := by exact_mod_cast (show j ≤ 8192 by omega)
  linarith

/-- The shared zero-frequency sample admits an exact real value. -/
theorem zero_node : logGamma (vertical 3 0) = (Real.log 2 : ℂ) := by
  convert logGamma_nat_sample 2 using 1 <;> norm_num [vertical, Nat.factorial]

end Fujii.Tangency.BlockGamma
