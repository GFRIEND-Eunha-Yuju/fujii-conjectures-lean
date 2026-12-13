import Fujii.OrderOneWitness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The integer slice of Fujii's kernel (p. 1) and the prime-race Laplace recursion
(pp. 8–9). The paper's order one is index one. All analytic claims concern positive inputs. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Fujii

/-- `integerKernel k t` is ξ(t,k) for k ≥ 1. Index zero is unused. -/
def integerKernel : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun t => Real.exp (-t)
  | k + 2 => fun t => ∫ v in Ioi (0 : ℝ), Real.exp (-v) * integerKernel (k+1) (t/v) / v

@[simp] theorem integerKernel_one (t : ℝ) : integerKernel 1 t = Real.exp (-t) := rfl

theorem integerKernel_succ (k : ℕ) (t : ℝ) : integerKernel (k+2) t =
    ∫ v in Ioi (0 : ℝ), Real.exp (-v) * integerKernel (k+1) (t/v) / v := rfl

@[fun_prop] theorem integerKernel_measurable (k : ℕ) : Measurable (integerKernel k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    cases k with
    | zero => exact Real.continuous_exp.measurable.comp measurable_id.neg
    | succ k =>
      have h : Measurable (fun p : ℝ × ℝ => Real.exp (-p.2) * integerKernel (k+1) (p.1/p.2) / p.2) :=
        ((Real.continuous_exp.measurable.comp measurable_snd.neg).mul
          (ih.comp (measurable_fst.div measurable_snd))).div measurable_snd
      exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

private lemma gammaMoment_integrable (m : ℕ) :
    IntegrableOn (fun v : ℝ => Real.exp (-v) * v^m) (Ioi 0) := by
  simpa [Real.rpow_natCast] using Real.GammaIntegral_convergent (show 0 < (m:ℝ)+1 by positivity)

private lemma gammaMoment_integral (m : ℕ) :
    (∫ v : ℝ in Ioi 0, Real.exp (-v) * v^m) = m.factorial := by
  simpa [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using
    (Real.Gamma_eq_integral (show 0 < (m:ℝ)+1 by positivity)).symm

private lemma mellinStep_bound (m : ℕ) {f : ℝ → ℝ} {C t : ℝ} (hf : Measurable f)
    (hbound : ∀ u > 0, ‖f u‖ ≤ C / u^(m+1)) (ht : 0 < t) :
    IntegrableOn (fun v => Real.exp (-v) * f (t/v) / v) (Ioi 0) ∧
    ‖∫ v in Ioi (0 : ℝ), Real.exp (-v) * f (t/v) / v‖ ≤ C / t^(m+1) * m.factorial := by
  have hdom (v : ℝ) (hv : 0 < v) : ‖Real.exp (-v) * f (t/v) / v‖ ≤
      C / t^(m+1) * (Real.exp (-v) * v^m) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hv]
    calc
      _ ≤ Real.exp (-v) * (C / (t/v)^(m+1)) / v := by
        gcongr; exact hbound _ (div_pos ht hv)
      _ = _ := by
        rw [div_pow, div_div_eq_mul_div, pow_succ]
        field_simp
  have hAE := (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))).mono (fun v hv => hdom v hv)
  have hmajor := (gammaMoment_integrable m).const_mul (C / t^(m+1))
  have hmeas : Measurable (fun v : ℝ => Real.exp (-v) * f (t/v) / v) := by fun_prop
  have hInt := hmajor.mono' hmeas.aestronglyMeasurable hAE
  refine ⟨hInt, (norm_integral_le_integral_norm _).trans ?_⟩
  exact (integral_mono_ae hInt.norm hmajor hAE).trans_eq (by rw [integral_const_mul, gammaMoment_integral])

/-- All positive integer decay powers, with the constant explicit in both indices. -/
theorem integerKernel_decay (k m : ℕ) {t : ℝ} (ht : 0 < t) : ‖integerKernel (k+1) t‖ ≤
    ((m+1).factorial : ℝ) * (m.factorial:ℝ)^k / t^(m+1) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_add, integerKernel_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_neg, pow_zero, mul_one]
    have hc : (0:ℝ) < (m+1).factorial := by positivity
    have h := (div_le_iff₀ hc).mp (Real.pow_div_factorial_le_exp t ht.le (m+1))
    rw [le_div_iff₀ (pow_pos ht _), ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    simpa [mul_comm] using h
  | succ k ih =>
    rw [integerKernel_succ]
    refine (mellinStep_bound m (integerKernel_measurable _) (fun u hu => ih hu) ht).2.trans_eq ?_
    rw [pow_succ]; ring

/-- The p-series majorant uses a constant independent of the convolution order. -/
theorem integerKernel_le_quadratic (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖integerKernel (k+1) t‖ ≤ 2 / t^2 := by
  simpa [Nat.factorial] using integerKernel_decay k 1 ht

theorem integerKernel_step_integrable (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v => Real.exp (-v) * integerKernel (k+1) (t/v) / v) (Ioi 0) :=
  (mellinStep_bound 1 (integerKernel_measurable _) (fun _ hu => integerKernel_le_quadratic k hu) ht).1

private lemma integral_Ioi_strict_pos {f : ℝ → ℝ} (hInt : IntegrableOn f (Ioi 0))
    (hp : ∀ t > 0, 0 < f t) : 0 < ∫ t in Ioi (0 : ℝ), f t := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hInt).2
  · rw [inter_eq_self_of_subset_right (fun t ht => (hp t ht).ne')]
    simp
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (hp t ht).le

theorem integerKernel_pos (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < integerKernel (k+1) t := by
  induction k generalizing t with
  | zero => exact Real.exp_pos _
  | succ k ih =>
    apply integral_Ioi_strict_pos (integerKernel_step_integrable k ht)
    exact fun v hv => div_pos (mul_pos (Real.exp_pos _) (ih (div_pos ht hv))) hv

private def invSquare (n : ℕ) : ℝ := ((n:ℝ)^2)⁻¹

private lemma summable_invSquare : Summable invSquare := Real.summable_nat_pow_inv.mpr (by decide)

/-- At `n = 0` the actual prime coefficient vanishes. At every other index the
quadratic bound gives an absolutely summable majorant. -/
theorem integerRace_term_bound (k n : ℕ) {X : ℝ} (hX : 0 < X) :
    ‖primeCoeff n * integerKernel (k+1) (n/X)‖ ≤ 2 * X^2 * ((n:ℝ)^2)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeCoeff]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ = ‖primeCoeff n‖ * ‖integerKernel (k+1) (n/X)‖ := norm_mul _ _
    _ ≤ 1 * (2 / ((n:ℝ)/X)^2) := mul_le_mul (abs_primeCoeff_le _) (integerKernel_le_quadratic k (div_pos hn' hX)) (norm_nonneg _) zero_le_one
    _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring

theorem integerRace_abs_summable (k : ℕ) {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => ‖primeCoeff n * integerKernel (k+1) (n/X)‖) :=
  (summable_invSquare.mul_left (2 * X^2)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => integerRace_term_bound k n hX)

/-- A uniform bound on the actual prime race, also controlling the Laplace density near zero. -/
theorem integerRace_bound (k : ℕ) {X : ℝ} (hX : 0 < X) :
    ‖race (integerKernel (k+1)) X‖ ≤ 2 * X^2 * ∑' n : ℕ, ((n:ℝ)^2)⁻¹ := by
  have hs := integerRace_abs_summable k hX
  exact (norm_tsum_le_tsum_norm hs).trans <| (hs.tsum_le_tsum
    (fun n => integerRace_term_bound k n hX) (summable_invSquare.mul_left _)).trans_eq
      (tsum_mul_left (a := 2 * X^2))

@[fun_prop] private lemma integerRace_measurable (k : ℕ) : Measurable (race (integerKernel k)) := by
  unfold race
  apply Measurable.tsum
  intro n
  fun_prop

/-- Change of variables `v = x*t`, retaining the multiplicative Haar factor `dt/t`. -/
private lemma integerKernel_scaled_succ (k : ℕ) (z : ℝ) {x : ℝ} (hx : 0 < x) :
    integerKernel (k+2) (x*z) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(x*t)) * integerKernel (k+1) (z/t) / t := by
  let f := fun v : ℝ => Real.exp (-v) * integerKernel (k+1) ((x*z)/v) / v
  calc
    _ = x * ∫ t in Ioi (0 : ℝ), f (x*t) := by
      simpa [f, smul_eq_mul, integerKernel_succ] using (integral_comp_mul_left_Ioi' f 0 hx).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [f]
      rw [mul_div_mul_left _ _ hx.ne']
      field_simp

private def laplaceTerm (k n : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-(x*t)) * (-primeCoeff n * integerKernel (k+1) (n/t)) / t

private lemma laplaceTerm_bound (k n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖laplaceTerm k n x t‖ ≤ (2 * invSquare n) * (Real.exp (-(x*t)) * t) := by
  rw [laplaceTerm, neg_mul (primeCoeff n), norm_div, norm_mul, norm_neg, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-(x*t)) * (2 * t^2 * invSquare n) / t := by
      gcongr; exact integerRace_term_bound k n ht
    _ = _ := by field_simp

private lemma scaledMoment_integrable (m : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x*t)) * t^m) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => Real.exp (-v) * v^m) 0 hx).mpr
    (by simpa only [mul_zero] using gammaMoment_integrable m)
  apply (h.div_const (x^m)).congr
  filter_upwards with t
  rw [mul_pow]
  field_simp

private lemma laplaceTerm_integrable (k n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (laplaceTerm k n x) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-(x*t)) * t) (Ioi 0) := by
    simpa using scaledMoment_integrable 1 hx
  have hm : Measurable (laplaceTerm k n x) := by unfold laplaceTerm; fun_prop
  exact (h.const_mul (2 * invSquare n)).mono' hm.aestronglyMeasurable <|
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))).mono fun _ ht => laplaceTerm_bound k n x ht

private lemma laplaceTerm_norm_sum (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun n => ∫ t in Ioi (0:ℝ), ‖laplaceTerm k n x t‖) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-(x*t)) * t) (Ioi 0) := by
    simpa using scaledMoment_integrable 1 hx
  let I := ∫ t : ℝ in Ioi 0, Real.exp (-(x*t)) * t
  refine ((summable_invSquare.mul_left 2).mul_right I).of_nonneg_of_le
    (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
  refine (integral_mono_ae (laplaceTerm_integrable k n hx).norm (h.const_mul (2 * invSquare n)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact laplaceTerm_bound k n x ht
  · rw [integral_const_mul]

/-- The paper's inverse-scale observable F_k. -/
def integerObservable (k : ℕ) (x : ℝ) : ℝ := -race (integerKernel k) (1/x)

theorem integerRace_one (X : ℝ) : race (integerKernel 1) X = expRace 1 X := by
  simp [race, expRace, expKernel]

@[simp] theorem integerObservable_one (x : ℝ) : integerObservable 1 x = orderOne x := by
  rw [integerObservable, integerRace_one, orderOne_eq]

/-- The prime sum and the Laplace integral exchange absolutely at every positive scale. -/
theorem integerObservable_laplace (k : ℕ) {x : ℝ} (hx : 0 < x) :
    integerObservable (k+2) x = ∫ t in Ioi (0:ℝ), Real.exp (-(x*t)) * integerObservable (k+1) (1/t) / t := by
  calc
    _ = ∑' n : ℕ, ∫ t in Ioi (0:ℝ), laplaceTerm k n x t := by
      rw [integerObservable, race, ← tsum_neg]
      apply tsum_congr
      intro n
      rw [div_div_eq_mul_div, div_one, mul_comm (n:ℝ) x, integerKernel_scaled_succ k _ hx,
        ← neg_mul, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      unfold laplaceTerm
      ring
    _ = ∫ t in Ioi (0:ℝ), ∑' n : ℕ, laplaceTerm k n x t :=
      integral_tsum_of_summable_integral_norm (fun n => laplaceTerm_integrable k n hx) (laplaceTerm_norm_sum k hx)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [integerObservable, one_div, inv_inv]
      simp only [laplaceTerm, race, neg_mul, div_eq_mul_inv, tsum_mul_right, tsum_mul_left, tsum_neg]

private def growthConstant : ℝ := 2 * ∑' n, invSquare n

private lemma growthConstant_nonneg : 0 ≤ growthConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg fun n => by unfold invSquare; positivity)

private def density (k : ℕ) (t : ℝ) : ℝ := integerObservable (k+1) (1/t) / t

@[fun_prop] private lemma density_measurable (k : ℕ) : Measurable (density k) := by
  unfold density
  simp only [integerObservable, one_div, inv_inv]
  fun_prop

private lemma density_bound (k : ℕ) {t : ℝ} (ht : 0 < t) : ‖density k t‖ ≤ growthConstant * t := by
  simp only [density, integerObservable, one_div, inv_inv, norm_div, norm_neg, Real.norm_of_nonneg ht.le]
  calc
    _ ≤ (2 * t^2 * ∑' n, invSquare n) / t := div_le_div_of_nonneg_right (integerRace_bound k ht) ht.le
    _ = _ := by unfold growthConstant; field_simp

private def laplaceMomentTerm (k j : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-(x*t)) * ((-t)^j * density k t)

private lemma laplaceMoment_bound (k j : ℕ) {d x t : ℝ} (hdx : d ≤ x) (ht : 0 < t) :
    ‖laplaceMomentTerm k j x t‖ ≤ growthConstant * (Real.exp (-(d*t)) * t^(j+1)) := by
  rw [laplaceMomentTerm, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdx ht.le))
  calc
    _ ≤ Real.exp (-(d*t)) * (t^j * (growthConstant*t)) :=
      mul_le_mul he (mul_le_mul_of_nonneg_left (density_bound k ht) (pow_nonneg ht.le _))
        (mul_nonneg (pow_nonneg ht.le _) (norm_nonneg _)) (Real.exp_pos _).le
    _ = _ := by rw [pow_succ]; ring

private lemma laplaceMoment_measurable (k j : ℕ) (x : ℝ) : Measurable (laplaceMomentTerm k j x) := by
  unfold laplaceMomentTerm
  fun_prop

private lemma laplaceMoment_integrable (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (laplaceMomentTerm k j x) (Ioi 0) := by
  refine ((scaledMoment_integrable (j+1) hx).const_mul growthConstant).mono'
    (laplaceMoment_measurable k j x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  exact laplaceMoment_bound k j le_rfl ht

/-- Absolute convergence of the density in the Laplace identity. -/
theorem integerObservable_laplace_integrable (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x*t)) * integerObservable (k+1) (1/t) / t) (Ioi 0) := by
  have h := laplaceMoment_integrable k 0 hx
  change IntegrableOn (fun t : ℝ => Real.exp (-(x*t)) * ((-t)^0 * (integerObservable (k+1) (1/t) / t))) (Ioi 0) at h
  simpa only [pow_zero, one_mul, mul_div_assoc] using h

/-- A strict all-scale sign at one integer order propagates to the next. -/
theorem integerObservable_pos_succ (k : ℕ) (hp : ∀ y > 0, 0 < integerObservable (k+1) y)
    {x : ℝ} (hx : 0 < x) : 0 < integerObservable (k+2) x := by
  rw [integerObservable_laplace k hx]
  apply integral_Ioi_strict_pos (integerObservable_laplace_integrable k hx)
  exact fun t ht => div_pos (mul_pos (Real.exp_pos _) (hp _ (one_div_pos.mpr ht))) ht

/-- The only sign input is the all-scale order-one result used on p. 9. -/
theorem integerRace_neg_of_orderOne (hbase : ∀ X > 0, expRace 1 X < 0) (k : ℕ)
    {X : ℝ} (hX : 0 < X) : race (integerKernel (k+1)) X < 0 := by
  have hp (j : ℕ) : ∀ y > 0, 0 < integerObservable (j+1) y := by
    induction j with
    | zero => exact fun y hy => by simpa [orderOne_eq] using hbase (1/y) (one_div_pos.mpr hy)
    | succ j ih => exact fun _ hy => integerObservable_pos_succ j ih hy
  simpa [integerObservable, one_div] using hp k (1/X) (one_div_pos.mpr hX)

private lemma laplaceMoment_hasDerivAt (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∫ t in Ioi (0:ℝ), laplaceMomentTerm k j y t)
      (∫ t in Ioi (0:ℝ), laplaceMomentTerm k (j+1) x t) x := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := laplaceMomentTerm k (j+1))
    (Ioi_mem_nhds (show x/2 < x by linarith))
    (Eventually.of_forall fun y => (laplaceMoment_measurable k j y).aestronglyMeasurable)
    (laplaceMoment_integrable k j hx) (laplaceMoment_measurable k (j+1) x).aestronglyMeasurable
    ?_ ((scaledMoment_integrable (j+1+1) (half_pos hx)).const_mul growthConstant) ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact fun y hy => laplaceMoment_bound k (j+1) (le_of_lt hy) ht
  · filter_upwards with t
    intro y _
    have h := (((hasDerivAt_id y).mul_const t).neg.exp).mul_const ((-t)^j * density k t)
    convert h using 1 <;> simp [laplaceMomentTerm, pow_succ, mul_comm, mul_assoc, mul_left_comm]

/-- Differentiation under the absolutely convergent Laplace integral on the open half-line. -/
theorem integerObservable_iteratedDeriv (k j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (integerObservable (k+2)) x = ∫ t in Ioi (0:ℝ),
      Real.exp (-(x*t)) * ((-t)^j * (integerObservable (k+1) (1/t) / t)) := by
  induction j generalizing x with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, one_mul, mul_div_assoc] using integerObservable_laplace k hx
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j (integerObservable (k+2)) =ᶠ[𝓝 x]
        (fun y => ∫ t in Ioi (0:ℝ), laplaceMomentTerm k j y t) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy
    exact h.deriv_eq.trans (laplaceMoment_hasDerivAt k j hx).deriv

theorem integerObservable_smooth (k : ℕ) : ContDiffOn ℝ ∞ (integerObservable (k+2)) (Ioi 0) := by
  apply contDiffOn_of_differentiableOn_deriv
  intro j _ x hx
  have h : iteratedDerivWithin j (integerObservable (k+2)) (Ioi 0) =ᶠ[𝓝 x]
      (fun y => ∫ t in Ioi (0:ℝ), laplaceMomentTerm k j y t) := by
    filter_upwards [Ioi_mem_nhds (show 0 < x from hx)] with y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).trans (integerObservable_iteratedDeriv k j hy)
  exact ((laplaceMoment_hasDerivAt k j hx).congr_of_eventuallyEq h).differentiableAt.differentiableWithinAt

theorem integerObservable_signedDeriv_pos (hbase : ∀ X > 0, expRace 1 X < 0) (k j : ℕ)
    {x : ℝ} (hx : 0 < x) : 0 < (-1:ℝ)^j * iteratedDeriv j (integerObservable (k+2)) x := by
  rw [integerObservable_iteratedDeriv k j hx, ← integral_const_mul]
  apply integral_Ioi_strict_pos ((laplaceMoment_integrable k j hx).const_mul ((-1:ℝ)^j))
  intro t ht
  have hpos : 0 < density k t := by
    simp only [density, integerObservable, one_div, inv_inv]
    exact div_pos (neg_pos.mpr (integerRace_neg_of_orderOne hbase k ht)) ht
  have hp : (-1:ℝ)^j * (-t)^j = t^j := by rw [← mul_pow]; simp
  calc
    0 < Real.exp (-(x*t)) * (t^j * density k t) := mul_pos (Real.exp_pos _) (mul_pos (pow_pos ht _) hpos)
    _ = (-1:ℝ)^j * laplaceMomentTerm k j x t := by
      unfold laplaceMomentTerm
      rw [← hp]
      ring

/-- The order-one obstruction is unconditional. -/
theorem integerObservable_one_not_completelyMonotone : ¬ CompletelyMonotone (integerObservable 1) := by
  have h : integerObservable 1 = fun x => -expRace 1 (1/x) := funext fun x =>
    (integerObservable_one x).trans (orderOne_eq x)
  rw [h]
  exact orderOne_not_completelyMonotone

/-- The complete-monotonicity threshold from p. 9, given the sign input from Theorem 2.2. -/
theorem integerObservable_completelyMonotone_iff (hbase : ∀ X > 0, expRace 1 X < 0)
    (k : ℕ) (hk : 1 ≤ k) : CompletelyMonotone (integerObservable k) ↔ 2 ≤ k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [integerObservable_one_not_completelyMonotone]
    | succ k =>
      exact iff_of_true ⟨integerObservable_smooth k, fun j _ hx => (integerObservable_signedDeriv_pos hbase k j hx).le⟩ (by omega)

end Fujii
