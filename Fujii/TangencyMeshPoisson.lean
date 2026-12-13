import Fujii.TangencyQuadratureBudget
import Mathlib.Analysis.Fourier.PoissonSummation

/-! # Poisson sampling with the tangency mesh

The angular-frequency integral is sampled at spacing `1/16`. The nonzero Fourier modes
are spaced by `32π`. The hypotheses on these modes are supplied by translating the
Mellin contour to its two edges. The result controls both signs of the discretization error.
-/
noncomputable section
open Filter MeasureTheory Asymptotics Complex
open scoped Topology FourierTransform
namespace Fujii.Tangency.Quadrature

/-- The integrand on the unit lattice, including the measure of one mesh interval. -/
def meshTerm (f : ℝ → ℂ) (u : ℝ) : ℂ := (1/16 : ℝ) • f (u/16)

/-- Fourier integral with angular frequency `v`, before the Mellin normalization. -/
def angularCoeff (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (((-v*t : ℝ) : ℂ) * I) * f t

@[simp] theorem angularCoeff_zero (f : ℝ → ℂ) : angularCoeff f 0 = ∫ t, f t := by simp [angularCoeff]

theorem fourier_meshTerm (f : ℝ → ℂ) (k : ℝ) :
    𝓕 (meshTerm f) k = angularCoeff f (32*Real.pi*k) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let g (t : ℝ) := Complex.exp (((-(32*Real.pi*k)*t : ℝ) : ℂ) * I) * f t
  have e (x : ℝ) : Complex.exp (↑(-2*Real.pi*x*k) * I) • meshTerm f x =
      (1/16 : ℝ) • g (x*(1/16)) := by
    rw [show -2*Real.pi*x*k = -(32*Real.pi*k)*(x*(1/16)) by ring]
    simp only [g, meshTerm, Complex.real_smul, smul_eq_mul, div_eq_mul_inv, one_mul]
    ring
  simp_rw [e]
  rw [integral_smul, Measure.integral_comp_mul_right, smul_smul]
  norm_num [angularCoeff,g]

private theorem mesh_decay {f : ℝ → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1024 * density 5 |t|) :
    (meshTerm f) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2:ℝ))) := by
  refine isBigO_iff.mpr ⟨64 * 36 * (24 * 128^4), ?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually_ge_atTop 1] with x hx
  rw [Real.norm_eq_abs] at hx
  have hpos : 0 < |x| := by linarith
  have hp : (5+|x|/16)^2 ≤ 36*|x|^2 := by
    have h : (5+|x|/16)^2 ≤ (6*|x|)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [h]
  have h4 := Real.pow_div_factorial_le_exp (|x|/128) (show 0 ≤ |x| / 128 by positivity) 4
  norm_num at h4
  have he : Real.exp (-(|x|/128)) ≤ (24 * 128^4) / |x|^4 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hpos _)]
    linarith only [h4]
  have h := hf (x/16)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<16)] at h
  simp only [density] at h
  rw [show -(|x|/16)/8 = -(|x|/128) by ring] at h
  have hprod := mul_le_mul hp he (Real.exp_pos _).le (by positivity)
  have hfinal : ‖f (x/16)‖ ≤ 1024 * (36*(24*128^4)/|x|^2) := by
    apply h.trans
    gcongr
    convert hprod using 1
    field_simp [hpos.ne'] <;> ring
  rw [meshTerm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/16),
    Real.rpow_neg (abs_nonneg x), Real.rpow_two, Real.norm_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv] using (show (1/16:ℝ) * ‖f (x/16)‖ ≤
      64 * 36 * (24 * 128^4) * (|x|^2)⁻¹ by
    calc _ ≤ (1/16:ℝ) * (1024 * (36*(24*128^4)/|x|^2)) := by gcongr
         _ = _ := by ring)

/-- Sum both geometric tails of the Fourier series after removing its zero mode. -/
private theorem geometric_alias {F : ℤ → ℂ} {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hpos : ∀ n : ℕ, ‖F ((n:ℤ)+1)‖ ≤ C * Real.exp (-L*((n:ℝ)+1)))
    (hneg : ∀ n : ℕ, ‖F (-((n:ℤ)+1))‖ ≤ C * Real.exp (-L*((n:ℝ)+1))) :
    Summable F ∧ ‖F 0 - (∑' k : ℤ, F k)‖ ≤ 2*C / (Real.exp L - 1) := by
  let a := Real.exp (-L)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have ha' : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  let G (n : ℕ) := (C*a) * a^n
  have g (n : ℕ) : C * Real.exp (-L*((n:ℝ)+1)) = G n := by
    rw [show -L*((n:ℝ)+1) = (n:ℝ)*(-L)+(-L) by ring, Real.exp_add, Real.exp_nat_mul]
    dsimp [G,a]; ring
  have gs : Summable G := (summable_geometric_of_lt_one ha ha').mul_left _
  have ge : ∑' n, G n = C / (Real.exp L - 1) := by
    rw [show (∑' n, G n) = (C*a) * ∑' n : ℕ, a^n from tsum_mul_left,
      tsum_geometric_of_lt_one ha ha']
    have h1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
    dsimp [a]; rw [Real.exp_neg]; field_simp <;> ring
  have hp (n : ℕ) : ‖F ((n:ℤ)+1)‖ ≤ G n := (hpos n).trans_eq (g n)
  have hn (n : ℕ) : ‖F (-((n:ℤ)+1))‖ ≤ G n := (hneg n).trans_eq (g n)
  have sp : Summable fun n : ℕ ↦ F ((n:ℤ)+1) := gs.of_norm_bounded hp
  have sn : Summable fun n : ℕ ↦ F (-((n:ℤ)+1)) := gs.of_norm_bounded hn
  have sp' : Summable fun n : ℕ ↦ F n := (summable_nat_add_iff 1).mp (by simpa using sp)
  have hsum := tsum_of_nat_of_neg_add_one sp' sn
  have hzero := sp'.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hzero
  rw [← hzero] at hsum
  have pbound := (norm_tsum_le_tsum_norm sp.norm).trans (sp.norm.tsum_le_tsum hp gs)
  have nbound := (norm_tsum_le_tsum_norm sn.norm).trans (sn.norm.tsum_le_tsum hn gs)
  rw [ge] at pbound nbound
  refine ⟨sp'.of_nat_of_neg_add_one sn, ?_⟩
  rw [hsum, show ∀ p n : ℂ, F 0 - (F 0 + p + n) = -(p+n) by intros; abel, norm_neg]
  exact (norm_add_le ..).trans ((add_le_add pbound nbound).trans_eq (by ring))

/-- The two strip edges control the discrepancy between the integral and the full lattice. -/
theorem poisson_mesh_error {f : ℝ → ℂ} (hc : Continuous f)
    (hf : ∀ t, ‖f t‖ ≤ 1024 * density 5 |t|) {C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ n : ℕ, ‖angularCoeff f (32*Real.pi*((n:ℝ)+1))‖ ≤
      C * Real.exp (-(32*Real.pi)*((n:ℝ)+1)))
    (hneg : ∀ n : ℕ, ‖angularCoeff f (32*Real.pi*(-((n:ℝ)+1)))‖ ≤
      C * Real.exp (-(32*Real.pi)*((n:ℝ)+1))) :
    ‖(∫ t, f t) - (∑' j : ℤ, meshTerm f j)‖ ≤ 2*C / (Real.exp (32*Real.pi)-1) := by
  have h := geometric_alias (F := fun k ↦ 𝓕 (meshTerm f) k) (L:=32*Real.pi) (by positivity) hC
    (fun n ↦ by simpa only [fourier_meshTerm, Int.cast_add, Int.cast_natCast, Int.cast_one] using hpos n)
    (fun n ↦ by simpa only [fourier_meshTerm, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hneg n)
  have ht : Continuous (meshTerm f) := by unfold meshTerm; fun_prop
  have p := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable ht (b:=2) (by norm_num) (mesh_decay hf) h.1 0
  simp at p
  rw [p]
  simpa only [Int.cast_zero, fourier_meshTerm f 0, mul_zero, angularCoeff_zero] using h.2

end Fujii.Tangency.Quadrature
