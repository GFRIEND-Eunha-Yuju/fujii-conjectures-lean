import Fujii.DigammaDifference
import Fujii.EffectiveMangoldtTail
import Fujii.BetaZeroMassArchimedean
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The logarithmic derivative of the Dirichlet beta function on the displaced
line of Lemma 2.1. All constants below are uniform in the height. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Fujii.EffectiveMangoldt

private lemma summable_shift {p : ℝ} (hp : p < -1) (k : ℕ) :
    Summable (fun j : ℕ ↦ ((j+k : ℕ) : ℝ)^p) :=
  (Real.summable_nat_rpow.mpr hp).comp_injective (add_left_injective k)

private lemma sum_from_two {p : ℝ} (hp : p < -1) :
    (∑' j : ℕ, ((j+2 : ℕ) : ℝ)^p) ≤ -1 / (p+1) := by
  apply le_of_tendsto' (summable_shift hp 2).tendsto_sum_tsum_nat
  intro N
  have h : AntitoneOn (fun x : ℝ ↦ x^p) (Icc 1 (1+N)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx.1) hxy (by linarith)
  calc
    _ = ∑ i ∈ Finset.range N, ((1 : ℝ) + ((i+1 : ℕ) : ℝ))^p := by
      apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf
    _ ≤ ∫ x in (1:ℝ)..1+N, x^p := h.sum_le_integral
    _ ≤ ∫ x in Ioi (1:ℝ), x^p := by
      rw [intervalIntegral.integral_of_le (by simp)]
      have hsub : Ioc (1:ℝ) (1+N) ⊆ Ioi 1 := fun _ hx ↦ hx.1
      apply setIntegral_mono_set (s := Ioc (1:ℝ) (1+N)) (integrableOn_Ioi_rpow_of_lt hp zero_lt_one) _ (.of_forall fun _ hx ↦ hsub hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _
    _ = _ := by rw [integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow]

private lemma log_le_fractional_power {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 3/2 * x^(1/4:ℝ) := by
  have h := Real.add_one_le_exp (Real.log x / 4 - 1)
  have h' : Real.log x / 4 ≤ Real.exp (Real.log x / 4) / Real.exp 1 := by
    rw [← Real.exp_sub]; linarith only [h]
  have hE : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h'' : Real.exp (Real.log x / 4) / Real.exp 1 ≤ (3/8) * Real.exp (Real.log x / 4) := by
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    have hmul := mul_le_mul_of_nonneg_left hE (Real.exp_pos (Real.log x / 4)).le
    linarith only [hmul]
  rw [Real.rpow_def_of_pos hx, show Real.log x * (1/4) = Real.log x / 4 by ring]
  linarith only [h', h'']

/-- An effective bound obtained directly from the absolutely convergent arithmetic series. -/
theorem beta_logDeriv_three_halves_le {z : ℂ} (hz : z.re = 3/2) : ‖logDeriv chi4.LFunction z‖ ≤ 6 := by
  obtain ⟨hs,hv⟩ := ExplicitFormulaBridge.chi4_vonMangoldt (show 1 < z.re by rw [hz]; norm_num)
  change Summable (LSeries.term signedMangoldt z) at hs
  have he : (∑' n, LSeries.term signedMangoldt z n) = -logDeriv chi4.LFunction z := by
    change LSeries signedMangoldt z = _ at hv
    simpa only [LSeries, logDeriv_apply, neg_div] using hv
  let p : ℝ := -5/4
  have hp : p < -1 := by norm_num [p]
  have hterm (n : ℕ) : ‖LSeries.term signedMangoldt z (n+2)‖ ≤ 3/2 * ((n+2 : ℕ):ℝ)^p := by
    let k : ℕ := n+2
    have hkp : 0 < (k : ℝ) := by dsimp [k]; positivity
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := k)
    have hL : ‖signedMangoldt k‖ ≤ Real.log k := by
      rw [signedMangoldt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
      exact (mul_le_of_le_one_left hΛ (chi4.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log
    change ‖LSeries.term signedMangoldt z k‖ ≤ _
    simp only [LSeries.norm_term_eq, ite_eq_right (show k ≠ 0 by dsimp [k]; omega), hz]
    calc _ ≤ (3/2 * (k:ℝ)^(1/4:ℝ)) / (k:ℝ)^(3/2:ℝ) := by
           exact div_le_div_of_nonneg_right (hL.trans (log_le_fractional_power hkp)) (Real.rpow_pos_of_pos hkp _).le
         _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hkp]; norm_num [p, k]
  have h0 : (∑ i ∈ Finset.range 2, ‖LSeries.term signedMangoldt z i‖) = 0 := by
    simp [Finset.sum_range_succ, signedMangoldt, ArithmeticFunction.vonMangoldt_apply_one, LSeries.term]
  calc
    _ = ‖∑' n, LSeries.term signedMangoldt z n‖ := by rw [he, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term signedMangoldt z n‖ := norm_tsum_le_tsum_norm hs.norm
    _ = ∑' n : ℕ, ‖LSeries.term signedMangoldt z (n+2)‖ := by
      rw [← hs.norm.sum_add_tsum_nat_add 2, h0, zero_add]
    _ ≤ ∑' n : ℕ, 3/2 * ((n+2 : ℕ) : ℝ)^p :=
      (hs.norm.comp_injective (add_left_injective 2)).tsum_le_tsum hterm ((summable_shift hp 2).mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      have h := sum_from_two hp
      have he : -1 / (p+1) = 4 := by norm_num [p]
      rw [he] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/2)).trans (by norm_num)

private lemma inv_sq_sum : (∑' n : ℕ, ((n+1 : ℕ) : ℝ)^(-2:ℝ)) ≤ 2 := by
  rw [(summable_shift (by norm_num : (-2:ℝ) < -1) 1).tsum_eq_zero_add]
  simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Nat.add_assoc, Nat.reduceAdd]
  have h := sum_from_two (by norm_num : (-2:ℝ) < -1)
  linarith

private lemma reciprocal_diff_bound {z : ℂ} (hz : 1 ≤ z.re) (k : ℕ) :
    ‖((1:ℂ)+k)⁻¹ - (z+k)⁻¹‖ ≤ ‖z-1‖ * ((k+1:ℕ):ℝ)^(-2:ℝ) := by
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  have hzr : (z+k).re = z.re + k := by simp
  have hkr : ((1:ℂ)+k).re = 1 + k := by simp
  have hk : z+k ≠ 0 := Complex.ne_zero_of_re_pos (by rw [hzr]; linarith only [hz,hpos])
  have hk' : (1:ℂ)+k ≠ 0 := Complex.ne_zero_of_re_pos (by rw [hkr]; linarith only [hpos])
  have hdiv : ((1:ℂ)+k)⁻¹ - (z+k)⁻¹ = (z-1)/(((1:ℂ)+k)*(z+k)) := by field_simp [hk,hk']; ring
  have hb : (k:ℝ)+1 ≤ ‖z+k‖ := by linarith only [hz,hzr,Complex.re_le_norm (z+k)]
  have hb' : (k:ℝ)+1 ≤ ‖(1:ℂ)+k‖ := by linarith only [hkr,Complex.re_le_norm (1+k)]
  rw [hdiv, norm_div, norm_mul]
  calc _ ≤ ‖z-1‖ / ((k:ℝ)+1)^2 := div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hpos)
           (by rw [sq]; exact mul_le_mul hb' hb hpos.le (norm_nonneg _))
       _ = _ := by
         rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos.le]
         norm_num [div_eq_mul_inv]

private lemma digamma_diff_bound {z : ℂ} (hz : 1 ≤ z.re) :
    ‖digamma z - digamma 1‖ ≤ ‖z-1‖ * 2 := by
  let b (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)^(-2 : ℝ)
  have hdiff := hasSum_digamma_sub (s := (1:ℂ)) (w := z) (by norm_num) (zero_lt_one.trans_le hz)
  have hsum : Summable b := summable_shift (p := -2) (by norm_num) 1
  have hcomp : HasSum (fun k ↦ ‖z-1‖ * b k) (‖z-1‖ * ∑' k, b k) := hsum.hasSum.mul_left _
  have hn := HasSum.norm_le_of_bounded (f := fun k : ℕ ↦ ((1:ℂ)+k)⁻¹ - (z+k)⁻¹)
    (g := fun k ↦ ‖z-1‖ * b k) hdiff hcomp (reciprocal_diff_bound hz)
  exact hn.trans (mul_le_mul_of_nonneg_left inv_sq_sum (norm_nonneg _))

private lemma norm_digamma_one : ‖digamma 1‖ = Real.eulerMascheroniConstant := by
  rw [digamma_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]

/-- The elementary digamma comparison on `Re z ≥ 1`, using the convergent reciprocal difference. -/
theorem norm_digamma_le_euler_add {z : ℂ} (hz : 1 ≤ z.re) :
    ‖digamma z‖ ≤ Real.eulerMascheroniConstant + 2 * ‖z-1‖ := by
  calc ‖digamma z‖ ≤ ‖digamma z - digamma 1‖ + ‖digamma 1‖ := (norm_le_insert' (digamma z) (digamma 1)).trans_eq (add_comm ..)
       _ ≤ ‖z-1‖ * 2 + Real.eulerMascheroniConstant := add_le_add (digamma_diff_bound hz) norm_digamma_one.le
       _ = _ := by ring

private theorem betaOdd : chi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
  norm_num

private abbrev completed := chi4.completedLFunction

private lemma completed_reflect (w : ℂ) : completed (1-w) =
    (4:ℂ)^(w-1/2) * chi4.rootNumber * completed w := by
  have hi : chi4⁻¹ = chi4 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv
  simpa only [hi, Nat.cast_ofNat] using ExplicitFormulaBridge.chi4_isPrimitive.completedLFunction_one_sub w

private lemma gamma_nonzero {w : ℂ} (hw : -1 < w.re) : chi4.gammaFactor w ≠ 0 := by
  rw [betaOdd.gammaFactor_def]
  exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma beta_as_quotient : chi4.LFunction = fun w ↦ completed w / chi4.gammaFactor w :=
  funext fun w ↦ chi4.LFunction_eq_completed_div_gammaFactor w (.inr (by decide))

private lemma completed_nonzero_pair {z : ℂ} (hz : z.re = -1/2) : completed z ≠ 0 ∧ completed (1-z) ≠ 0 := by
  have hr : chi4.LFunction (1-z) ≠ 0 := ExplicitFormulaBridge.chi4_nonzero_of_one_le_re (by simp [hz]; norm_num)
  rw [beta_as_quotient] at hr
  have hc : completed (1-z) ≠ 0 := fun h ↦ hr (by simp [h])
  exact ⟨fun h ↦ hc (by simp [completed_reflect, h]), hc⟩

/-- The displaced line has no zeros, also at height zero. -/
theorem beta_nonzero_neg_half {z : ℂ} (hz : z.re = -1/2) : chi4.LFunction z ≠ 0 := by
  rw [beta_as_quotient]
  exact div_ne_zero (completed_nonzero_pair hz).1 (gamma_nonzero (by rw [hz]; norm_num))

private lemma logDeriv_beta_completed {w : ℂ} (hw : -1 < w.re) (hc : completed w ≠ 0) :
    logDeriv chi4.LFunction w = logDeriv completed w - (-Complex.log (Real.pi:ℂ) + digamma ((w+1)/2))/2 := by
  have hg := gamma_nonzero hw
  have hg' : Gammaℝ (w+1) ≠ 0 := by rwa [betaOdd.gammaFactor_def] at hg
  have hd := (differentiable_Gammaℝ_inv (w+1)).inv (inv_ne_zero hg')
  change DifferentiableAt ℂ (fun s : ℂ ↦ ((Gammaℝ s)⁻¹)⁻¹) (w+1) at hd
  have hd' : DifferentiableAt ℂ chi4.gammaFactor w := by
    rw [funext betaOdd.gammaFactor_def]
    exact (show DifferentiableAt ℂ Gammaℝ (w+1) by simpa only [inv_inv] using hd).comp w (differentiableAt_id.add_const 1)
  rw [beta_as_quotient, logDeriv_fun_div w hc hg (DirichletCharacter.differentiable_completedLFunction chi4_ne_one w) hd',
    GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma hg, ite_eq_right betaOdd.not_even]

private lemma completed_logDeriv_reflect (z : ℂ) (hc : completed z ≠ 0) :
    -logDeriv completed (1-z) = Complex.log 4 + logDeriv completed z := by
  let P (s : ℂ) := (4:ℂ)^(s-1/2)
  have h4 : (4:ℂ) ≠ 0 := by norm_num
  have hε := DirichletCharacter.rootNumber_ne_zero ExplicitFormulaBridge.chi4_isPrimitive
  have hp : P z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h4)
  have hdP := ((hasDerivAt_id z).sub_const (1/2:ℂ)).const_cpow (.inl h4)
  have hdp : HasDerivAt P (Complex.log 4 * P z) z := by simpa [P, mul_comm] using hdP
  have hlP : logDeriv P z = Complex.log 4 := by rw [logDeriv_apply, hdp.deriv, mul_div_cancel_right₀ _ hp]
  have hd := DirichletCharacter.differentiable_completedLFunction chi4_ne_one
  have hEq : (fun s : ℂ ↦ completed (1-s)) = fun s ↦ (P s * chi4.rootNumber) * completed s := funext completed_reflect
  have hinner : HasDerivAt (fun s : ℂ ↦ 1-s) (-1) z := (hasDerivAt_id z).const_sub 1
  calc -logDeriv completed (1-z) = logDeriv completed (1-z) * (-1) := by ring
       _ = logDeriv (fun s : ℂ ↦ completed (1-s)) z := by
         rw [logDeriv_fun_comp (f := completed) (g := fun s : ℂ ↦ 1-s) (hd _) hinner.differentiableAt, hinner.deriv]
       _ = logDeriv (fun s ↦ (P s * chi4.rootNumber) * completed s) z := congrArg (fun f : ℂ → ℂ ↦ logDeriv f z) hEq
       _ = logDeriv (fun s ↦ P s * chi4.rootNumber) z + logDeriv completed z :=
           logDeriv_fun_mul (f := fun s ↦ P s * chi4.rootNumber) (g := completed) z (mul_ne_zero hp hε) hc
             (hdp.differentiableAt.mul_const _) (hd z)
       _ = _ := by rw [logDeriv_mul_const (f := P) z _ hε, hlP]

/-- Reflection formula for the *uncompleted* beta logarithmic derivative on the displaced line. -/
theorem beta_logDeriv_reflect_neg_half {z : ℂ} (hz : z.re = -1/2) :
    logDeriv chi4.LFunction z = -logDeriv chi4.LFunction (1-z) - (Real.log (4/Real.pi):ℂ) -
      (digamma ((z+1)/2) + digamma (((1-z)+1)/2))/2 := by
  obtain ⟨hc, hr⟩ := completed_nonzero_pair hz
  rw [logDeriv_beta_completed (by rw [hz]; norm_num) hc,
    logDeriv_beta_completed (by simp [hz]; norm_num) hr,
    Real.log_div (by norm_num) Real.pi_ne_zero, Complex.ofReal_sub,
    Complex.ofReal_log (show 0 ≤ (4:ℝ) by norm_num), Complex.ofReal_log Real.pi_nonneg, Complex.ofReal_ofNat]
  linear_combination -(completed_logDeriv_reflect z hc)

private lemma log_conductor_bound : ‖(Real.log (4/Real.pi):ℂ)‖ ≤ 1/3 := by
  have h1 : 1 ≤ 4/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have h2 : 4/Real.pi ≤ 4/3 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1)]
  linarith only [h2, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)]

/-- Uniform effective bound for the uncompleted logarithmic derivative used in Lemma 2.1. -/
theorem beta_logDeriv_neg_half_le {z : ℂ} (hz : z.re = -1/2) : ‖logDeriv chi4.LFunction z‖ ≤ 10 + |z.im| := by
  let w : ℂ := (z+1)/2
  let v : ℂ := (1-z+1)/2
  have hwr : w.re = 1/4 := by simp [w,hz]; norm_num
  have hvr : v.re = 5/4 := by simp [v,hz]; norm_num
  have hwi : w.im = z.im/2 := by simp [w]
  have hvi : v.im = -z.im/2 := by simp [v]
  have hw : ‖w‖ ≤ 1/4 + |z.im|/2 := by simpa [hwr,hwi,abs_div] using Complex.norm_le_abs_re_add_abs_im w
  have hv : ‖v-1‖ ≤ 1/4 + |z.im|/2 := by
    have := Complex.norm_le_abs_re_add_abs_im (v-1)
    norm_num [hvr,hvi,abs_div] at this ⊢; exact this
  have hwI : ‖w⁻¹‖ ≤ 4 := by
    have h := Complex.re_le_norm w
    rw [hwr] at h
    rw [norm_inv, inv_eq_one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖w‖)).mpr (by linarith only [h])
  have hrec := Complex.digamma_apply_add_one w (fun n e ↦ by
    have h := congrArg Complex.re e; simp [hwr] at h; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hdw := norm_digamma_le_euler_add (z := w+1) (by simp [hwr])
  rw [add_sub_cancel_right] at hdw
  have hdv := norm_digamma_le_euler_add (z := v) (by rw [hvr]; norm_num)
  have hw' : ‖digamma w‖ ≤ ‖digamma (w+1)‖ + ‖w⁻¹‖ := by
    calc _ = ‖digamma (w+1) - w⁻¹‖ := by rw [hrec,add_sub_cancel_right]
         _ ≤ _ := norm_sub_le ..
  have hb := beta_logDeriv_three_halves_le (z := 1-z) (by simp [hz]; norm_num)
  rw [beta_logDeriv_reflect_neg_half hz]
  change ‖-logDeriv chi4.LFunction (1-z) - (Real.log (4/Real.pi):ℂ) - (digamma w + digamma v)/2‖ ≤ _
  calc _ ≤ (‖logDeriv chi4.LFunction (1-z)‖ + ‖(Real.log (4/Real.pi):ℂ)‖) + (‖digamma w‖ + ‖digamma v‖)/2 := by
          apply (norm_sub_le ..).trans
          rw [norm_div, Complex.norm_ofNat]
          gcongr
          · simpa only [norm_neg] using norm_sub_le (-logDeriv chi4.LFunction (1-z)) (Real.log (4/Real.pi):ℂ)
          · exact norm_add_le ..
       _ ≤ _ := by linarith only [hb, log_conductor_bound, hw', hwI, hdw, hdv, hw, hv, Real.eulerMascheroniConstant_lt_two_thirds]

end Fujii.EffectiveMangoldt
