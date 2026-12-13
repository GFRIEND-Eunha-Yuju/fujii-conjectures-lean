import Fujii.WeightedHistory.Euler
import Fujii.IntegerIdentification
import Fujii.MellinPair

/-! # Fujii's historical prime sum with `log p` and kernel order two

The sum is in the paper's shrinking variable, not in the large-scale variable.
The proof uses absolute Mellin convergence, prime dilation, and Bochner Fubini. -/
noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
namespace Fujii.WeightedHistory

/-- The historical observable, not the later unweighted conjecture. -/
def weightedSum (x : ℝ) : ℝ := ∑' p : Nat.Primes, coeff p.val * integerKernel 2 (p.val*x)

/-- Literal indexing, argument order, real character and logarithm as in the introduction. -/
theorem weightedSum_eq_printed (x : ℝ) : weightedSum x = ∑' n : ℕ,
    if n.Prime ∧ 2 < n then ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * Real.log n *
      integerKernel 2 (x*n) else 0 := by
  unfold weightedSum
  trans ∑' n : ℕ, coeff n * integerKernel 2 ((n : ℝ)*x)
  · apply tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (f := fun n : ℕ ↦ coeff n * integerKernel 2 ((n : ℝ)*x))
    intro n hn; by_contra hp; exact hn (by simp [coeff, primeCoeff, show ¬n.Prime from hp])
  apply tsum_congr; intro n
  by_cases h : n.Prime ∧ 2 < n <;> simp [coeff, primeCoeff, h, mul_comm (n : ℝ) x]

/-- Pointwise absolute convergence: the displayed `tsum` is an ordinary prime sum for x > 0. -/
theorem weightedSummable {x : ℝ} (hx : 0 < x) :
    Summable (fun p : Nat.Primes ↦ ‖coeff p.val * integerKernel 2 (p.val*x)‖) := by
  have h := (summable_log_powers (by norm_num : (1:ℝ)<2)).mul_right (2/x^2)
  apply h.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro p
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  calc
    _ ≤ Real.log p.val * (2 / ((p.val : ℝ)*x)^2) := by
      rw [norm_mul, Real.norm_eq_abs (coeff _)]
      exact mul_le_mul (abs_coeff_le p) (integerKernel_le_quadratic 1 (mul_pos hp hx))
        (norm_nonneg _) (Real.log_nonneg (by exact_mod_cast p.prop.one_le))
    _ = _ := by rw [Real.rpow_neg hp.le, Real.rpow_two, mul_pow]; ring

lemma weightedSum_measurable : Measurable weightedSum :=
  Measurable.tsum fun (p : Nat.Primes) ↦ by
    change Measurable (fun t : ℝ ↦ coeff p.val * integerKernel 2 ((p.val : ℝ)*t))
    exact measurable_const.mul ((integerKernel_measurable 2).comp (measurable_const.mul measurable_id))

/-- The recursive real kernel, not just the contour-defined kernel, has multiplier Γ(s)². -/
theorem kernel_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t ↦ (integerKernel 2 t : ℂ)) s (Gamma s ^ 2) := by
  have he (t : ℝ) (ht : 0 < t) : (integerKernel 2 t : ℂ) = inverseKernel 1 2 t :=
    (inverseKernel_one_nat_eq_integerKernel (k := 2) (by decide) ht).symm
  constructor
  · exact (inverseKernel_mellinConvergent one_pos (by norm_num : (0:ℝ)<2) hs).congr
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht ↦ by dsimp only; rw [he t ht])
  · unfold mellin
    rw [setIntegral_congr_fun (g := fun t : ℝ ↦ (t:ℂ)^(s-1) • inverseKernel 1 2 t)
      measurableSet_Ioi (fun t ht ↦ by dsimp only; rw [he t ht])]
    change mellin (inverseKernel 1 2) s = _
    rw [inverseKernel_mellin one_pos (by norm_num) hs, show (2:ℝ) = 1+1 by norm_num,
      mellinSymbol_add, mellinSymbol_one one_pos hs]; simp [pow_two]

/-- Absolute Mellin convergence and the exact prime multiplier for the weighted race. -/
theorem weightedSum_hasMellin {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t ↦ (weightedSum t : ℂ)) s (Gamma s ^ 2 * series s) := by
  let K (t : ℝ) : ℂ := integerKernel 2 t
  let F (p : Nat.Primes) (t : ℝ) : ℂ :=
    (t : ℂ)^(s-1) * ((coeff p.val : ℂ) * K ((p.val : ℝ)*t))
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hpos (p : Nat.Primes) : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hK := kernel_hasMellin (zero_lt_one.trans hs)
  have hF (p : Nat.Primes) : Integrable (F p) ν :=
    ((MellinConvergent.comp_mul_left (f := K) (s := s) (hpos p)).mpr hK.1).const_smul
      (coeff p.val : ℂ)
  let f (u : ℝ) := u^(s.re-1) * integerKernel 2 u
  have hnorm (p : Nat.Primes) : ∫ t, ‖F p t‖ ∂ν =
      (|coeff p.val| * (p.val : ℝ)^(-s.re)) * ∫ t, f t ∂ν := by
    let q : ℝ := p.val
    have hq : 0 < q := hpos p
    have he (t : ℝ) (ht : 0 < t) : ‖F p t‖ =
        (|coeff p.val| / q^(s.re-1)) * f (q*t) := by
      simp only [F, K, f, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos (integerKernel_pos 1 (mul_pos (hpos p) ht)),
        norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, Real.mul_rpow hq.le ht.le]
      change _ = _ * (_ * integerKernel 2 ((p.val : ℝ)*t))
      field_simp [(Real.rpow_pos_of_pos hq (s.re-1)).ne']
    change (∫ t in Ioi 0, ‖F p t‖) = _
    rw [setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun t ht ↦ he t ht), integral_const_mul,
      integral_comp_mul_left_Ioi f 0 hq, mul_zero, smul_eq_mul]
    change _ = (|coeff p.val| * q^(-s.re)) * ∫ t in Ioi 0, f t
    rw [Real.rpow_sub hq, Real.rpow_one, Real.rpow_neg hq.le]
    field_simp [hq.ne', (Real.rpow_pos_of_pos hq s.re).ne']
  have hsum : Summable (fun p : Nat.Primes ↦ ∫ t, ‖F p t‖ ∂ν) := by
    simp_rw [hnorm]
    apply Summable.mul_right
    exact (summable_log_powers hs).of_nonneg_of_le (fun p ↦ mul_nonneg (abs_nonneg _) (by positivity))
      (fun p ↦ mul_le_mul_of_nonneg_right (abs_coeff_le p) (by positivity))
  have hpoint (t : ℝ) : (∑' p, F p t) = (t : ℂ)^(s-1) * (weightedSum t : ℂ) := by
    simp only [F, K, weightedSum, Complex.ofReal_tsum, ofReal_mul, tsum_mul_left]
  have hInt : Integrable (fun t ↦ ∑' p, F p t) ν := by
    refine ⟨AEStronglyMeasurable.tsum (fun p ↦ (hF p).1), ?_⟩
    calc
      ∫⁻ t, ‖∑' p, F p t‖ₑ ∂ν ≤ ∫⁻ t, ∑' p, ‖F p t‖ₑ ∂ν :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' p, ENNReal.ofReal (∫ t, ‖F p t‖ ∂ν) := by
        rw [lintegral_tsum (fun p ↦ (hF p).1.eNorm)]
        exact tsum_congr fun p ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF p)).symm
      _ < ⊤ := hsum.tsum_ofReal_lt_top
  have hatom (p : Nat.Primes) : ∫ t, F p t ∂ν = Gamma s ^ 2 * atom p s := by
    change mellin (fun t ↦ (coeff p.val : ℂ) • K ((p.val : ℝ)*t)) s = _
    rw [mellin_const_smul, mellin_comp_mul_left K s (hpos p)]
    simp only [K, hK.2, smul_eq_mul, atom, ofReal_natCast]; ring
  constructor
  · exact hInt.congr (.of_forall hpoint)
  · change (∫ t, (t : ℂ)^(s-1) * (weightedSum t : ℂ) ∂ν) = _
    simp_rw [← hpoint]
    rw [← integral_tsum_of_summable_integral_norm hF hsum]
    simp only [hatom, series, tsum_mul_left]

/-- Mellin transform in terms of the true logarithmic derivative on the Euler half-plane. -/
theorem weightedSum_hasMellin_logDeriv {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t ↦ (weightedSum t : ℂ)) s (Gamma s ^ 2 *
      (deriv Landau.eulerRemainder s - deriv chi4.LFunction s / chi4.LFunction s)) := by
  have hn : chi4.LFunction s ≠ 0 := by rw [Landau.beta_eq_exp_primeSeries hs]; exact exp_ne_zero _
  rw [beta_deriv_eq_weighted hs, mul_div_cancel_left₀ _ hn, sub_sub_cancel]
  exact weightedSum_hasMellin hs

end Fujii.WeightedHistory
