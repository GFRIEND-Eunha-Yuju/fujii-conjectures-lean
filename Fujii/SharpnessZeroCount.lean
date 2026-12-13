import Fujii.SharpnessCountReflection

/-! Connect the finite top-edge certificate to the existing analytic multiplicity count
and to the catalog of Hardy sign changes. The two integer cutoffs are strict. -/
noncomputable section
open Complex Set
namespace Fujii.SharpnessZeroCount

/-- The quantity enclosed by `count_contour` in the numerical source. -/
def countQuotient (p : TopPartition) : ℝ :=
  (SharpnessZeroCatalog.betaTheta 1127 + (betaTop 2).arg + p.argSum 2 (1/2)) / Real.pi

/-- No hypothesis on the zero set appears here. Each leaf only needs the strict midpoint
modulus bound. The count is the sum of analytic multiplicities in the closed source window. -/
theorem count_eq_top_data (p : TopPartition) (h : p.Valid 2 (1/2)) :
    (betaZeroCount 0 1127 : ℝ) = countQuotient p := by
  have hr : (2:ℝ) ∈ Icc (1/2:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  have hl : (1/2:ℝ) ∈ Icc (1/2:ℝ) 2 := ⟨le_rfl,by norm_num⟩
  have ht := p.nonzero hr hl h
  rw [uIcc_of_ge hl.2] at ht
  have hn := rectangle_count (T := 1127) (by norm_num) (strip_avoids_top ht)
  have hc : RectangleIntegral completionSlope (vertical (-1) 0) (vertical 2 1127) =
      (2 * (Real.pi:ℂ) * I) * (betaZeroCount 0 1127:ℂ) := by
    rw [← hn, RectangleIntegral', smul_eq_mul]
    have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hp, I_ne_zero]
  have him := congrArg Complex.im hc
  rw [folded_rectangle_im ht, right_vertical_phase, p.phase hr hl h, completionLog_critical_im] at him
  have hi (n : ℕ) : ((2 * (Real.pi : ℂ) * I) * (n : ℂ)).im = 2 * Real.pi * n := by
    norm_num [mul_im, mul_re]
  rw [hi] at him
  rw [countQuotient, eq_div_iff Real.pi_ne_zero]
  dsimp only [betaTop]; linarith only [him]

/-- Exact integer isolation for the numerical window used at height 1127. -/
theorem count_1000_of_top_data (p : TopPartition) (hd : p.Valid 2 (1/2))
    (hlo : 999 < countQuotient p) (hhi : countQuotient p < 1001) : betaZeroCount 0 1127 = 1000 := by
  rw [← count_eq_top_data p hd] at hlo hhi
  have h1 : 999 < betaZeroCount 0 1127 := by exact_mod_cast hlo
  have h2 : betaZeroCount 0 1127 < 1001 := by exact_mod_cast hhi
  omega

/-- A downstream catalog consumer with the counted-window premise discharged by finite
contour data. The strict Hardy sign products are an independent numerical input. -/
theorem catalog_of_top_data {d : ℕ} {points : List ℕ} (hd : 0 < d) (hlen : points.length = 2000)
    (hchain : List.IsChain (· < ·) (points ++ [1127*d]))
    (hsign : ∀ i : Fin 1000, SharpnessZeroCatalog.betaHardy (SharpnessZeroCatalog.scaledEndpoint d points (2*i.val)) *
      SharpnessZeroCatalog.betaHardy (SharpnessZeroCatalog.scaledEndpoint d points (2*i.val+1)) < 0)
    (p : TopPartition) (hdisks : p.Valid 2 (1/2)) (hlo : 999 < countQuotient p) (hhi : countQuotient p < 1001) :
    ∃ e : Fin 1000 ≃ ↥SharpnessZeroCatalog.positiveStripWindow, ∀ i, (e i).val.val.re = 1/2 ∧
      (e i).val.val.im ∈ Set.Ioo (SharpnessZeroCatalog.scaledEndpoint d points (2*i.val))
        (SharpnessZeroCatalog.scaledEndpoint d points (2*i.val+1)) ∧ zeroMultiplicity (e i).val = 1 :=
  SharpnessZeroCatalog.catalog1000_of_scaledTable hd hlen hchain hsign (count_1000_of_top_data p hdisks hlo hhi)

end Fujii.SharpnessZeroCount
