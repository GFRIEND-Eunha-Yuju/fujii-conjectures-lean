import Fujii.VerticalDecay
import Mathlib.Analysis.MellinInversion

/-! Mellin inversion for the kernel of §§1 and 3. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace Fujii

/-- The exponential slice is recovered pointwise on any positive Mellin line. -/
theorem mellinInv_symbol_one {a σ x : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hx : 0 < x) :
    mellinInv σ (mellinSymbol a 1) x = (expKernel a x : ℂ) := by
  let f : ℝ → ℂ := fun t => (expKernel a t : ℂ)
  have heq (t : ℝ) : mellinSymbol a 1 (vertical σ t) = mellin f (vertical σ t) := by
    rw [mellinSymbol_one ha (by simpa), expKernel_mellin ha (by simpa)]
  have hcong : mellinInv σ (mellinSymbol a 1) x = mellinInv σ (mellin f) x := by
    unfold mellinInv
    simp_rw [show ∀ t : ℝ, mellinSymbol a 1 ((σ : ℂ) + t * I) = mellin f ((σ : ℂ) + t * I) from heq]
  rw [hcong]
  apply mellinInv_mellin_eq σ f hx (expKernel_mellinConvergent ha (by simpa))
  · exact (mellinSymbol_verticalIntegrable ha one_pos hσ).congr (.of_forall heq)
  · dsimp [f, expKernel]
    fun_prop (disch := positivity)

/-- The absolute integral of the symbol on a vertical line bounds the inverse kernel. -/
def lineMass (a r σ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖mellinSymbol a r (vertical σ t)‖

theorem norm_mellinInv_le {a r σ x : ℝ} (hx : 0 < x) :
    ‖mellinInv σ (mellinSymbol a r) x‖ ≤ lineMass a r σ * x ^ (-σ) := by
  have hfac : 0 ≤ 1 / (2 * Real.pi) := by positivity
  rw [mellinInv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
  calc
    _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖(x : ℂ) ^ (-vertical σ t) • mellinSymbol a r (vertical σ t)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hfac
    _ = _ := by
      simp_rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, vertical_re]
      rw [integral_const_mul, lineMass]; ring

end Fujii
