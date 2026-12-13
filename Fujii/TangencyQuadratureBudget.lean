import Mathlib

/-! # The explicit tail budgets for the local Mellin calculation

The mesh of spacing `1/16` includes both 0 and 512. Consequently the first
omitted positive sample has index 8193. All integrals here have angular
frequency as their variable and use Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology
namespace Fujii.Tangency.Quadrature

/-- Polynomial weight times the common exponential decay on a positive half-line. -/
def density (m x : ℝ) := (m + x) ^ 2 * Real.exp (-x / 8)

/-- Closed form of the integral of `density m` from `b` to infinity. -/
def moment (m b : ℝ) := 8 * ((m+b)^2 + 16*(m+b) + 128) * Real.exp (-b / 8)

lemma density_nonneg (m x : ℝ) : 0 ≤ density m x := by unfold density; positivity

lemma moment_nonneg (m b : ℝ) : 0 ≤ moment m b := by
  have h : 0 ≤ (m+b)^2 + 16*(m+b) + 128 := by nlinarith [sq_nonneg (m+b+8)]
  exact mul_nonneg (mul_nonneg (by norm_num) h) (Real.exp_pos _).le

private lemma exp_decay_deriv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (-t/8))
    ((-1/8)*Real.exp (-x/8)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ -t/8) ((-1:ℝ)/8) x :=
    ((hasDerivAt_id x).neg.div_const 8)
  simpa only [mul_comm] using h.exp

lemma moment_deriv (m x : ℝ) : HasDerivAt (moment m) (-density m x) x := by
  have d := (hasDerivAt_id x).const_add m
  have p := (((d.pow 2).add (d.const_mul 16)).add_const 128).const_mul 8
  convert p.mul (exp_decay_deriv x) using 1
  · rfl
  · simp [density]; ring

private lemma neg_moment_deriv (m x : ℝ) : HasDerivAt (fun u ↦ -moment m u) (density m x) x := by
  have h : HasDerivAt (fun u ↦ -moment m u) (- -density m x) x := (moment_deriv m x).neg
  rw [neg_neg] at h
  exact h

private theorem moment_limit (m : ℝ) : Tendsto (moment m) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun x : ℝ ↦ x^k * Real.exp (-x/8)) atTop (𝓝 0) := by
    convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (1/8) (by norm_num) using 1
    funext x; rw [Real.rpow_natCast]; congr 2; ring
  have t := ((h 2).add ((h 1).const_mul (2*m+16))).add ((h 0).const_mul (m^2+16*m+128))
  convert t.const_mul 8 using 1
  · funext x; simp [moment]; ring
  · ring

/-- Evaluation of the continuous half-line used on the strip edges and the prime tail. -/
theorem integral_density (m b : ℝ) : (∫ x in Ioi b, density m x) = moment m b := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x ↦ -moment m x) (g' := density m) (a := b) (l := 0)
    (fun x _ ↦ neg_moment_deriv m x) (fun x _ ↦ density_nonneg m x)
    (by simpa using (moment_limit m).neg)
  simpa using h

theorem integrableOn_density (m b : ℝ) : IntegrableOn (density m) (Ioi b) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun x ↦ -moment m x) (l := 0)
    (fun x _ ↦ neg_moment_deriv m x) (fun x _ ↦ density_nonneg m x)
    (by simpa using (moment_limit m).neg)

private lemma density_deriv (m x : ℝ) : HasDerivAt (density m)
    ((m+x)*(16-(m+x))/8 * Real.exp (-x/8)) x := by
  convert (((hasDerivAt_id x).const_add m).pow 2).mul (exp_decay_deriv x) using 1
  · rfl
  · simp; ring

private lemma density_anti (m : ℝ) : AntitoneOn (density m) (Ici (16-m)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ ↦
    (density_deriv m x).continuousAt.continuousWithinAt) (fun x _ ↦
    (density_deriv m x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' : 16-m ≤ x := interior_subset hx
  have h1 : 0 ≤ m+x := by linarith
  have h2 : 16-(m+x) ≤ 0 := by linarith
  rw [(density_deriv m x).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h1 h2) (by norm_num)) (Real.exp_pos _).le

private lemma lower_rectangle {m a b : ℝ} (hm : 16 ≤ m+a) (hab : a ≤ b) :
    (b-a)*density m b ≤ moment m a - moment m b := by
  have hc : Continuous (density m) := continuous_iff_continuousAt.mpr
    (fun t ↦ (density_deriv m t).continuousAt)
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    (f := fun _ ↦ density m b) (g := density m) (continuous_const.intervalIntegrable a b)
    (hc.intervalIntegrable a b) (fun x hx ↦ density_anti m (by change 16-m ≤ x; linarith [hx.1])
      (by change 16-m ≤ b; linarith) hx.2)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -moment m t) (f' := density m) (a := a) (b := b)
    (fun x _ ↦ neg_moment_deriv m x) (hc.intervalIntegrable a b)
  rw [intervalIntegral.integral_const, e, smul_eq_mul] at h
  linarith only [h]

/-- Right-endpoint rectangle rule beyond the last retained sample. -/
theorem sampled_tail {m b h : ℝ} (hm : 16 ≤ m+b) (hh : 0 ≤ h) :
    Summable (fun j : ℕ ↦ h * density m (b+((j:ℝ)+1)*h)) ∧
    (∑' j : ℕ, h * density m (b+((j:ℝ)+1)*h)) ≤ moment m b := by
  let f (j : ℕ) := h * density m (b+((j:ℝ)+1)*h)
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg hh (density_nonneg ..)
  have bound (n : ℕ) : (∑ j ∈ range n, f j) ≤ moment m b - moment m (b+(n:ℝ)*h) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ (n:ℝ)*h := mul_nonneg n.cast_nonneg hh
      have hrect := lower_rectangle (m := m) (a := b+(n:ℝ)*h) (b := b+((n:ℝ)+1)*h)
        (by linarith) (by linarith)
      rw [show b+((n:ℝ)+1)*h-(b+(n:ℝ)*h) = h by ring] at hrect
      rw [sum_range_succ, Nat.cast_succ]
      dsimp only [f]; linarith only [ih,hrect]
  have hle (n : ℕ) : ∑ j ∈ range n, f j ≤ moment m b :=
    (bound n).trans (sub_le_self _ (moment_nonneg ..))
  exact ⟨summable_of_sum_range_le hf hle, Real.tsum_le_of_sum_range_le hf hle⟩

/-- Bound the outer sum at `j=8193,8194,...` on the positive frequency axis. -/
theorem sample_512 : (∑' j : ℕ, (1/16 : ℝ) * density 5 (((8193:ℝ)+j)/16)) ≤
    moment 5 512 := by
  convert (sampled_tail (m := 5) (b := 512) (h := 1/16) (by norm_num) (by norm_num)).2 using 2
  funext j; congr 2; ring

/-- The three unnormalized errors fit within the tolerance in `QuadratureError`. -/
theorem total_budget :
    (4:ℝ)^16 / (15*512^15) * 20000 * moment 17 0 + 1024 * moment 5 512 +
    4096 * moment 5 0 / (Real.exp (32 * Real.pi) - 1) < 1/10^18 := by
  have he : (27/10:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h64 : (27/10:ℝ)^64 ≤ Real.exp 64 := by
    simpa using (show (27/10:ℝ)^64 ≤ Real.exp (64 * 1) from
      (by rw [show (64:ℝ) * 1 = (64:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul];
          exact pow_le_pow_left₀ (by norm_num) he _))
  have h96 : (2:ℝ)^96 ≤ Real.exp (32*Real.pi) := by
    have hh : (2:ℝ)^96 ≤ (Real.exp 1)^96 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h' : (Real.exp 1)^96 = Real.exp 96 := by rw [← Real.exp_nat_mul]; norm_num
    exact (hh.trans_eq h').trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three]))
  have hsmall : Real.exp (-(64:ℝ)) ≤ 1/(27/10:ℝ)^64 := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h64
  have halias : (1:ℝ) / (Real.exp (32*Real.pi)-1) ≤ 1/((2:ℝ)^96-1) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [h96])
  have hscaled := mul_le_mul_of_nonneg_left halias (show (0:ℝ) ≤ 7634944 by norm_num)
  norm_num [moment] at hsmall hscaled ⊢
  rw [← div_eq_mul_inv] at hscaled
  linarith only [hsmall,hscaled]

end Fujii.Tangency.Quadrature
