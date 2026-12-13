import Fujii.TangencyCertificate
import Fujii.TangencyGammaMajorants
import Fujii.TangencyMeshPoisson
import Fujii.TangencyQuadratureIntegral

/-! # Fourier aliases of the finite Mellin prime sum in §4

The angular coefficient uses `exp (-v * t*I)`. Translation changes the log scale to
`y - v`, so shifting the Mellin line from `d` to `e` contributes `exp ((d - e) * v)`.
On the central line `d = 3` the upper edge `e = 4` controls positive frequencies
and the lower edge `e = 2` controls negative frequencies. The envelope is evaluated
at the original `y` on both edges. The Poisson estimate uses angular spacing `32π`.
-/
noncomputable section
open MeasureTheory Complex

namespace Fujii.Tangency.MeshShift

/-- Modulating at angular frequency `v` translates the real log scale by `-v`. -/
theorem truncatedAngular_eq_integral (w : Weight) (d r y v : ℝ) (P : Finset ℕ) :
    Quadrature.angularCoeff (truncatedTerm w d r y P) v =
      Real.exp (d * v) • ∫ t : ℝ, truncatedTerm w d r (y - v) P t := by
  have phase (t : ℝ) : Complex.exp (((-v * t : ℝ) : ℂ) * I) * Complex.exp (vertical d t * y) =
      (Real.exp (d * v) : ℂ) * Complex.exp (vertical d t * ((y - v : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [vertical, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have scaled (t : ℝ) : Complex.exp (((-v * t : ℝ) : ℂ) * I) * truncatedTerm w d r y P t =
      Real.exp (d * v) • truncatedTerm w d r (y - v) P t := by
    simp only [truncatedTerm, Complex.real_smul]
    rw [mul_left_comm (Complex.exp _) _ _, phase t]
    ac_rfl
  simp only [Quadrature.angularCoeff, scaled, integral_smul]

/-- Contour shift with the forward Fourier convention, for any finite set and log scale. -/
theorem truncatedAngular_shift (w : Weight) {d e r : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hr : 0 < r) (y v : ℝ) (P : Finset ℕ) :
    Quadrature.angularCoeff (truncatedTerm w d r y P) v =
      Real.exp ((d - e) * v) • Quadrature.angularCoeff (truncatedTerm w e r y P) v := by
  rw [truncatedAngular_eq_integral w d r y v P, truncatedAngular_eq_integral w e r y v P,
    truncatedIntegral_shift w hd he hr (y - v) P, smul_smul, ← Real.exp_add,
    show (d - e) * v + e * v = d * v by ring]

private lemma angularCoeff_neg_eq (f : ℝ → ℂ) (ξ : ℝ) :
    Quadrature.angularCoeff f (-ξ) = ∫ t : ℝ, f t * raceCharacter t ξ := by
  unfold Quadrature.angularCoeff
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [neg_neg, Complex.ofReal_mul, raceCharacter]
  rw [mul_comm (ξ : ℂ) (t : ℂ), mul_comm (Complex.exp _) (f t)]

/-- With the positive-sign character of race inversion the contour factor is `exp ((e - d) * ξ)`. -/
theorem truncatedFourier_shift (w : Weight) {d e r : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hr : 0 < r) (y ξ : ℝ) (P : Finset ℕ) :
    (∫ t : ℝ, truncatedTerm w d r y P t * raceCharacter t ξ) =
      Real.exp ((e - d) * ξ) • ∫ t : ℝ, truncatedTerm w e r y P t * raceCharacter t ξ := by
  simpa only [angularCoeff_neg_eq, show (d - e) * (-ξ) = (e - d) * ξ by ring] using
    truncatedAngular_shift w hd he hr y (-ξ) P

end Fujii.Tangency.MeshShift

namespace Fujii.Tangency.MeshAlias
open MeshShift Quadrature

/-- The signed odd-prime polynomial through 512, with the weight on the current contour. -/
abbrev cutoffTerm (w : Weight) (d r y t : ℝ) : ℂ :=
  w.eval (vertical d t) * mellinSymbol 1 r (vertical d t) *
    PrimeFringe.polynomial 512 d t * Complex.exp (vertical d t * y)

/-- Exact shift at the prime cutoff used by the tangency mesh. -/
theorem cutoffAngular_shift (w : Weight) {d e r : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hr : 0 < r) (y v : ℝ) :
    angularCoeff (cutoffTerm w d r y) v = Real.exp ((d - e) * v) • angularCoeff (cutoffTerm w e r y) v :=
  truncatedAngular_shift w hd he hr y v ((Finset.Icc 3 512).filter Nat.Prime)

/-- Each edge coefficient is bounded by the mass of the two half-line Gamma envelopes. -/
theorem norm_angularCoeff_edge (w : Weight) {d r y : ℝ} (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (hr : r ∈ orders) (hy : y ∈ heights) (v : ℝ) :
    ‖angularCoeff (cutoffTerm w d r y) v‖ ≤ 2048 * moment 5 0 := by
  have h (t : ℝ) : ‖Complex.exp (((-v * t : ℝ) : ℂ) * I) * cutoffTerm w d r y t‖ ≤
      1024 * density 5 |t| := by
    have hχ : ‖Complex.exp (((-v * t : ℝ) : ℂ) * I)‖ = 1 := by simp [Complex.norm_exp]
    rw [norm_mul, hχ, one_mul]
    exact norm_truncated_integrand_le_density w hd hr hy t
  exact (norm_integral_le_twice_moment h).trans_eq (by ring)

/-- Exponential decay on both frequency half-lines, uniform on the closed tangency box. -/
theorem norm_angularCoeff_cutoff (w : Weight) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    (v : ℝ) : ‖angularCoeff (cutoffTerm w 3 r y) v‖ ≤ 2048 * moment 5 0 * Real.exp (-|v|) := by
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num [orderLo]) hr.1
  have edge (e : ℝ) (he : 1 ≤ e) (hd : e = 2 ∨ e = 3 ∨ e = 4) :
      ‖angularCoeff (cutoffTerm w 3 r y) v‖ ≤ 2048 * moment 5 0 * Real.exp ((3 - e) * v) := by
    rw [cutoffAngular_shift w (d := 3) (by norm_num) he hr' y v, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _) _]
    exact mul_le_mul_of_nonneg_right (norm_angularCoeff_edge w hd hr hy v) (Real.exp_pos _).le
  rcases le_total 0 v with hv | hv
  · simpa only [abs_of_nonneg hv, show ((3 : ℝ) - 4) * v = -v by ring] using
      edge 4 (by norm_num) (Or.inr (Or.inr rfl))
  · simpa only [abs_of_nonpos hv, neg_neg, show ((3 : ℝ) - 2) * v = v by ring] using
      edge 2 (by norm_num) (Or.inl rfl)

/-- The first component bounds the positive alias and the second bounds the negative alias. -/
theorem cutoff_alias_modes (w : Weight) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) (n : ℕ) :
    ‖angularCoeff (cutoffTerm w 3 r y) (32 * Real.pi * ((n : ℝ) + 1))‖ ≤
        2048 * moment 5 0 * Real.exp (-(32 * Real.pi) * ((n : ℝ) + 1)) ∧
    ‖angularCoeff (cutoffTerm w 3 r y) (32 * Real.pi * (-((n : ℝ) + 1)))‖ ≤
        2048 * moment 5 0 * Real.exp (-(32 * Real.pi) * ((n : ℝ) + 1)) := by
  have h : 0 ≤ 32 * Real.pi * ((n : ℝ) + 1) := by positivity
  constructor
  · simpa only [abs_of_nonneg h, neg_mul] using norm_angularCoeff_cutoff w hr hy (32 * Real.pi * ((n : ℝ) + 1))
  · simpa only [mul_neg, abs_neg, abs_of_nonneg h, neg_mul] using
      norm_angularCoeff_cutoff w hr hy (32 * Real.pi * (-((n : ℝ) + 1)))

/-- Error of the entire spacing-`1/16` grid before Mellin normalization. -/
theorem cutoff_mesh_error (w : Weight) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    ‖(∫ t : ℝ, cutoffTerm w 3 r y t) - (∑' j : ℤ, meshTerm (cutoffTerm w 3 r y) j)‖ ≤
      4096 * moment 5 0 / (Real.exp (32 * Real.pi) - 1) := by
  have hc : Continuous (cutoffTerm w 3 r y) :=
    continuous_truncatedTerm w (by norm_num : (0 : ℝ) < 3) r y ((Finset.Icc 3 512).filter Nat.Prime)
  have h := poisson_mesh_error hc (norm_truncated_integrand_le_density w (Or.inr (Or.inl rfl)) hr hy)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048) (moment_nonneg 5 0))
    (fun n ↦ (cutoff_alias_modes w hr hy n).1) (fun n ↦ (cutoff_alias_modes w hr hy n).2)
  simpa only [← mul_assoc, show (2 : ℝ) * 2048 = 4096 by norm_num] using h

/-- Same grid estimate with the `1/(2π)` normalization of `Tangency.line`. -/
theorem cutoff_mesh_error_normalized (w : Weight) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    ‖truncatedLine w 3 r y ((Finset.Icc 3 512).filter Nat.Prime) -
        (1 / (2 * Real.pi) : ℝ) • (∑' j : ℤ, meshTerm (cutoffTerm w 3 r y) j)‖ ≤
      (1 / (2 * Real.pi)) * (4096 * moment 5 0 / (Real.exp (32 * Real.pi) - 1)) := by
  rw [truncatedLine, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (cutoff_mesh_error w hr hy) (by positivity)

/-- Normalized full-grid Poisson discrepancy on the prime set used by the tangency certificate. -/
theorem certificatePrimes_mesh_error_normalized (w : Weight) {r y : ℝ}
    (hr : r ∈ orders) (hy : y ∈ heights) :
    ‖(1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, truncatedTerm w 3 r y Certificate.primes t) -
        (1 / (2 * Real.pi) : ℝ) •
          (∑' j : ℤ, meshTerm (truncatedTerm w 3 r y Certificate.primes) j)‖ ≤
      (1 / (2 * Real.pi)) * (4096 * moment 5 0 / (Real.exp (32 * Real.pi) - 1)) :=
  cutoff_mesh_error_normalized w hr hy

end Fujii.Tangency.MeshAlias
