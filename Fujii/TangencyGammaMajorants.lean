import Fujii.TangencyBox
import Fujii.TangencyMeshShift
import Fujii.TangencyPrimeFringe
import Fujii.TangencyQuadratureBudget

/-! # Explicit Gamma majorants on the tangency contours

The Gamma recurrence controls every power of the height by shifting to the right,
where `Fujii.norm_Gamma_le_real` bounds the shifted Gamma factor. Summing these
bounds against the exponential series gives a negative binomial series on each
positive integer line. On the order interval, `c = 3/5` gives decay at rate `1/8`.
The signed prime polynomial and the complementary full-line integrand then satisfy
the pointwise bounds used in `Quadrature.total_budget` for all four mesh weights.
-/

noncomputable section

namespace Fujii.Tangency

private theorem gamma_moment_le_factorial (k n : ℕ) (t : ℝ) :
    |t| ^ n * ‖Complex.Gamma (vertical (k + 1) t)‖ ≤ ((n + k).factorial : ℝ) := by
  let z := vertical (k + 1) t
  have hpos (j : ℕ) : 0 < (z + j).re := by
    simp only [z, Complex.add_re, vertical_re, Complex.natCast_re]
    positivity
  have hshift (j : ℕ) : |t| ^ j * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + j)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have him : |t| ≤ ‖z + j‖ := by simpa [z] using Complex.abs_im_le_norm (z + j)
      have hne : z + j ≠ 0 := fun h ↦ by simpa [h] using hpos j
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul, pow_succ]
      calc
        _ = |t| * (|t| ^ j * ‖Complex.Gamma z‖) := by ring
        _ ≤ _ := mul_le_mul him ih (by positivity) (norm_nonneg _)
  refine (hshift n).trans ((norm_Gamma_le_real (hpos n)).trans_eq ?_)
  have hre : (z + n).re = ((n + k : ℕ) : ℝ) + 1 := by
    simp [z, add_assoc, add_comm, add_left_comm]
  rw [hre, Real.Gamma_nat_eq_factorial]

/-- Exponential decay on the line with real part `k + 1`, for every `0 ≤ c < 1`. -/
theorem norm_Gamma_vertical_nat_le_exp (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1) (t : ℝ) :
    ‖Complex.Gamma (vertical (k + 1) t)‖ ≤
      (k.factorial : ℝ) * ((1 - c)⁻¹) ^ (k + 1) * Real.exp (-(c * |t|)) := by
  let G := ‖Complex.Gamma (vertical (k + 1) t)‖
  have hexp : HasSum (fun n : ℕ ↦ (c * |t|) ^ n / (n.factorial : ℝ)) (Real.exp (c * |t|)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hbin := (hasSum_choose_mul_geometric_of_norm_lt_one k
    (show ‖c‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hc])).mul_left (k.factorial : ℝ)
  have hcoeff (n : ℕ) : (c * |t|) ^ n / (n.factorial : ℝ) * G ≤
      (k.factorial : ℝ) * (((n + k).choose k : ℝ) * c ^ n) := by
    have hfac : ((n + k).choose k : ℝ) * (n.factorial : ℝ) * (k.factorial : ℝ) =
        ((n + k).factorial : ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
    have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [mul_pow, div_mul_eq_mul_div, div_le_iff₀ hn]
    calc
      _ = c ^ n * (|t| ^ n * G) := by ring
      _ ≤ c ^ n * ((n + k).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left (gamma_moment_le_factorial k n t) (pow_nonneg hc n)
      _ = _ := by rw [← hfac]; ring
  have hsum := hasSum_le hcoeff (hexp.mul_right G) hbin
  calc
    G = (Real.exp (c * |t|) * G) * Real.exp (-(c * |t|)) := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := by
      simpa only [one_div, inv_pow] using mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le

private theorem mellinSymbol_integer_majorant (k : ℕ) {r C : ℝ} (hr : r ∈ orders) (hC : 0 ≤ C)
    (hsize : ((k.factorial : ℝ) * (5 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤ C ^ 9) (t : ℝ) :
    ‖mellinSymbol 1 r (vertical (k + 1) t)‖ ≤ C * Real.exp (-|t| / 8) := by
  let B := (k.factorial : ℝ) * (5 / 2 : ℝ) ^ (k + 1)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ (by norm_num))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hrlo : (5 : ℝ) / 24 ≤ r := (by norm_num [orderLo] : (5 : ℝ) / 24 ≤ orderLo).trans hr.1
  have hrhi : r ≤ (2 : ℝ) / 9 := hr.2.trans (by norm_num [orderHi])
  have hconst : B ^ r ≤ C := by
    refine (Real.rpow_le_rpow_of_exponent_le hB hrhi).trans ?_
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hB₀ _) hC (by decide : (9 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hB₀, show (2 / 9 : ℝ) * (9 : ℕ) = 2 by norm_num,
      Real.rpow_two]
    exact hsize
  have hgamma : ‖Complex.Gamma (vertical (k + 1) t)‖ ≤ B * Real.exp (-(3 / 5 * |t|)) := by
    simpa only [B, show (1 - 3 / 5 : ℝ)⁻¹ = 5 / 2 by norm_num] using
      norm_Gamma_vertical_nat_le_exp k (c := 3 / 5) (by norm_num) (by norm_num) t
  have hdecay : -(3 / 5 * |t|) * r ≤ -|t| / 8 := by
    linarith only [mul_le_mul_of_nonneg_right hrlo (abs_nonneg t)]
  rw [norm_mellinSymbol one_pos r (by rw [vertical_re]; positivity)]
  simp only [Complex.ofReal_one, div_one]
  calc
    _ ≤ (B * Real.exp (-(3 / 5 * |t|))) ^ r := Real.rpow_le_rpow (norm_nonneg _) hgamma
      ((by norm_num : (0 : ℝ) ≤ 5 / 24).trans hrlo)
    _ = B ^ r * Real.exp (-(3 / 5 * |t|) * r) := by
      rw [Real.mul_rpow hB₀ (Real.exp_pos _).le, Real.exp_mul]
    _ ≤ _ := mul_le_mul hconst (Real.exp_le_exp.mpr hdecay) (Real.exp_pos _).le hC

/-- Uniform Mellin-symbol bound on the lines at `2`, `3`, and `4`. -/
theorem norm_mellinSymbol_le_four_exp {d r : ℝ} (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (hr : r ∈ orders) (t : ℝ) :
    ‖mellinSymbol 1 r (vertical d t)‖ ≤ 4 * Real.exp (-|t| / 8) := by
  rcases hd with rfl | rfl | rfl
  · convert mellinSymbol_integer_majorant 1 hr (C := 4) (by norm_num)
      (by norm_num [Nat.factorial]) t using 1
    norm_num
  · convert mellinSymbol_integer_majorant 2 hr (C := 4) (by norm_num)
      (by norm_num [Nat.factorial]) t using 1
    norm_num
  · convert mellinSymbol_integer_majorant 3 hr (C := 4) (by norm_num)
      (by norm_num [Nat.factorial]) t using 1
    norm_num

/-- Uniform Mellin-symbol bound on the line at `16` used for the prime tail. -/
theorem norm_mellinSymbol_sixteen_le_exp {r : ℝ} (hr : r ∈ orders) (t : ℝ) :
    ‖mellinSymbol 1 r (vertical 16 t)‖ ≤ 20000 * Real.exp (-|t| / 8) := by
  convert mellinSymbol_integer_majorant 15 hr (C := 20000) (by norm_num)
    (by norm_num [Nat.factorial]) t using 1
  norm_num

/-- The order derivative inserts the normalized logarithm of Gamma on the small lines. -/
theorem norm_logGamma_mul_mellinSymbol_le_four_exp {d r : ℝ} (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (hr : r ∈ orders) (t : ℝ) :
    ‖logGamma (vertical d t) * mellinSymbol 1 r (vertical d t)‖ ≤
      (1 + d + |t|) ^ 2 * (4 * Real.exp (-|t| / 8)) := by
  have hd₁ : 1 ≤ d := by rcases hd with rfl | rfl | rfl <;> norm_num
  rw [norm_mul]
  exact mul_le_mul (norm_logGamma_vertical_le hd₁ t) (norm_mellinSymbol_le_four_exp hd hr t)
    (norm_nonneg _) (sq_nonneg _)

/-- The logarithmically weighted Mellin-symbol bound on the prime-tail line. -/
theorem norm_logGamma_mul_mellinSymbol_sixteen_le_exp {r : ℝ} (hr : r ∈ orders) (t : ℝ) :
    ‖logGamma (vertical 16 t) * mellinSymbol 1 r (vertical 16 t)‖ ≤
      (17 + |t|) ^ 2 * (20000 * Real.exp (-|t| / 8)) := by
  rw [norm_mul]
  have hw := norm_logGamma_vertical_le (d := 16) (by norm_num) t
  norm_num only [show (1 : ℝ) + 16 = 17 by norm_num] at hw
  exact mul_le_mul hw (norm_mellinSymbol_sixteen_le_exp hr t) (norm_nonneg _) (sq_nonneg _)

/-- Every log height in the closed tangency box has scale at most four. -/
theorem exp_height_le_four {y : ℝ} (hy : y ∈ heights) : Real.exp y ≤ 4 := by
  have hc : 0 < scaleCenter := by norm_num [scaleCenter]
  calc
    Real.exp y ≤ Real.exp (logCenter + logRadius) := Real.exp_le_exp.mpr hy.2
    _ = scaleCenter * Real.exp logRadius := by rw [Real.exp_add, logCenter, Real.exp_log hc]
    _ ≤ scaleCenter * (1 / (1 - logRadius)) := mul_le_mul_of_nonneg_left
      (Real.exp_bound_div_one_sub_of_interval (by norm_num [logRadius]) (by norm_num [logRadius])) hc.le
    _ ≤ 4 := by norm_num [scaleCenter, logRadius]

private theorem exp_nat_mul_height_le (k : ℕ) {y : ℝ} (hy : y ∈ heights) :
    Real.exp ((k : ℝ) * y) ≤ (4 : ℝ) ^ k := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_height_le_four hy) k

private theorem norm_integrand_le_density (w : MeshShift.Weight) {d r C : ℝ} (hd : 1 ≤ d)
    (y t : ℝ) (hM : ‖mellinSymbol 1 r (vertical d t)‖ ≤ C * Real.exp (-|t| / 8)) :
    ‖MeshShift.integrand w r y (vertical d t)‖ ≤
      Real.exp (d * y) * C * Quadrature.density (1 + d) |t| := by
  have hE : ‖Complex.exp (vertical d t * (y : ℂ))‖ = Real.exp (d * y) := by simp [Complex.norm_exp]
  rw [MeshShift.integrand, norm_mul, norm_mul, hE]
  calc
    _ ≤ ((1 + d + |t|) ^ 2 * (C * Real.exp (-|t| / 8))) * Real.exp (d * y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (w.norm_eval_vertical_le hd t) hM (norm_nonneg _)
        (sq_nonneg _)) (Real.exp_pos _).le
    _ = _ := by unfold Quadrature.density; ring

/-- Pointwise bound for the retained odd-prime Dirichlet polynomial on the three mesh lines. -/
theorem norm_truncated_integrand_le_density (w : MeshShift.Weight) {d r y : ℝ}
    (hd : d = 2 ∨ d = 3 ∨ d = 4) (hr : r ∈ orders) (hy : y ∈ heights) (t : ℝ) :
    ‖w.eval (vertical d t) * mellinSymbol 1 r (vertical d t) * PrimeFringe.polynomial 512 d t *
        Complex.exp (vertical d t * y)‖ ≤ 1024 * Quadrature.density 5 |t| := by
  have hstrip : d ∈ Set.Icc (2 : ℝ) 4 := by rcases hd with rfl | rfl | rfl <;> constructor <;> norm_num
  have hE : Real.exp (d * y) ≤ 256 := by
    rcases hd with rfl | rfl | rfl
    · exact (exp_nat_mul_height_le 2 hy).trans (by norm_num)
    · exact (exp_nat_mul_height_le 3 hy).trans (by norm_num)
    · exact (exp_nat_mul_height_le 4 hy).trans (by norm_num)
  have hD : Quadrature.density (1 + d) |t| ≤ Quadrature.density 5 |t| := by
    unfold Quadrature.density
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply pow_le_pow_left₀ (by linarith only [hstrip.1, abs_nonneg t])
    linarith only [hstrip.2]
  have hI := norm_integrand_le_density w ((by norm_num : (1 : ℝ) ≤ 2).trans hstrip.1) y t
    (norm_mellinSymbol_le_four_exp hd hr t)
  have hfactor : w.eval (vertical d t) * mellinSymbol 1 r (vertical d t) *
        PrimeFringe.polynomial 512 d t * Complex.exp (vertical d t * y) =
      MeshShift.integrand w r y (vertical d t) * PrimeFringe.polynomial 512 d t := by
    unfold MeshShift.integrand
    ring
  rw [hfactor, norm_mul]
  calc
    _ ≤ ‖MeshShift.integrand w r y (vertical d t)‖ * 1 :=
      mul_le_mul_of_nonneg_left (PrimeFringe.norm_prime_polynomial_strip hstrip t) (norm_nonneg _)
    _ ≤ Real.exp (d * y) * 4 * Quadrature.density (1 + d) |t| := by simpa only [mul_one] using hI
    _ ≤ (256 * 4) * Quadrature.density 5 |t| := mul_le_mul
      (mul_le_mul_of_nonneg_right hE (by norm_num)) hD (Quadrature.density_nonneg ..) (by norm_num)
    _ = _ := by norm_num

/-- Pointwise bound for the omitted Dirichlet series on the entire line with real part `16`. -/
theorem norm_prime_tail_integrand_le_density (w : MeshShift.Weight) {r y : ℝ}
    (hr : r ∈ orders) (hy : y ∈ heights) (t : ℝ) :
    ‖MeshShift.integrand w r y (vertical 16 t) *
        (racePrimeFourier 16 t - PrimeFringe.polynomial 512 16 t)‖ ≤
      (4 : ℝ) ^ 16 / (15 * 512 ^ 15) * 20000 * Quadrature.density 17 |t| := by
  have hP : ‖racePrimeFourier 16 t - PrimeFringe.polynomial 512 16 t‖ ≤
      1 / (15 * (512 : ℝ) ^ 15) := by
    apply (PrimeFringe.norm_prime_tail_512 t).trans_eq
    rw [Real.rpow_neg (by norm_num), show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hI : ‖MeshShift.integrand w r y (vertical 16 t)‖ ≤
      Real.exp (16 * y) * 20000 * Quadrature.density 17 |t| := by
    simpa only [show (1 : ℝ) + 16 = 17 by norm_num] using
      norm_integrand_le_density w (by norm_num : (1 : ℝ) ≤ 16) y t (norm_mellinSymbol_sixteen_le_exp hr t)
  have hI' := hI.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_nat_mul_height_le 16 hy) (by norm_num : (0 : ℝ) ≤ 20000))
    (Quadrature.density_nonneg 17 |t|))
  rw [norm_mul]
  calc
    _ ≤ ((4 : ℝ) ^ 16 * 20000 * Quadrature.density 17 |t|) * (1 / (15 * 512 ^ 15)) :=
      mul_le_mul hI' hP (norm_nonneg _) ((norm_nonneg _).trans hI')
    _ = _ := by ring

/-- The full Mellin term minus the signed cutoff, with the Dirichlet factor before the exponential. -/
theorem norm_term_sub_truncated_integrand_le_density (w : MeshShift.Weight) {r y : ℝ}
    (hr : r ∈ orders) (hy : y ∈ heights) (t : ℝ) :
    ‖term 16 r y (fun u ↦ w.eval (vertical 16 u)) t -
        w.eval (vertical 16 t) * mellinSymbol 1 r (vertical 16 t) * PrimeFringe.polynomial 512 16 t *
          Complex.exp (vertical 16 t * y)‖ ≤
      (4 : ℝ) ^ 16 / (15 * 512 ^ 15) * 20000 * Quadrature.density 17 |t| := by
  have hfactor : term 16 r y (fun u ↦ w.eval (vertical 16 u)) t -
        w.eval (vertical 16 t) * mellinSymbol 1 r (vertical 16 t) * PrimeFringe.polynomial 512 16 t *
          Complex.exp (vertical 16 t * y) =
      MeshShift.integrand w r y (vertical 16 t) * (racePrimeFourier 16 t - PrimeFringe.polynomial 512 16 t) := by
    unfold term MeshShift.integrand
    ring
  rw [hfactor]
  exact norm_prime_tail_integrand_le_density w hr hy t

end Fujii.Tangency
