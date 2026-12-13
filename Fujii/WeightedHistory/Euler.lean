import Fujii.LandauConverseEuler
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The weighted prime series for the mod-four character

Differentiation is justified on compactly smaller half-planes, before continuation.
The correction to the prime part of `-β'/β` is **minus the derivative** of the
higher-power correction in the ordinary logarithmic Euler product. -/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace Fujii.WeightedHistory
open Landau

/-- The real coefficient; `primeCoeff` is zero at two and outside the odd primes. -/
def coeff (n : ℕ) : ℝ := primeCoeff n * Real.log n

/-- The logarithmic weight is present on each prime, not in a denominator. -/
def atom (p : Nat.Primes) (s : ℂ) : ℂ := (coeff p.val : ℂ) * (p.val : ℂ)^(-s)

def series (s : ℂ) : ℂ := ∑' p : Nat.Primes, atom p s

lemma abs_coeff_le (p : Nat.Primes) : |coeff p.val| ≤ Real.log p.val := by
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_le
  rw [coeff, abs_mul, abs_of_nonneg (Real.log_nonneg hp)]
  exact mul_le_of_le_one_left (Real.log_nonneg hp) (abs_primeCoeff_le _)

lemma summable_log_powers {d : ℝ} (hd : 1 < d) :
    Summable (fun p : Nat.Primes ↦ Real.log p.val * (p.val : ℝ)^(-d)) := by
  let e := (d-1)/2
  have he : 0 < e := by dsimp [e]; linarith
  have hde : e-d < -1 := by dsimp [e]; linarith
  have h : Summable (fun p : Nat.Primes ↦ (p.val : ℝ)^(e-d) / e) := ((Real.summable_nat_rpow.mpr hde).comp_injective Subtype.val_injective).div_const e
  apply h.of_nonneg_of_le
  · intro p; exact mul_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_le)) (by positivity)
  intro p
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  calc
    _ ≤ ((p.val : ℝ)^e / e) * (p.val : ℝ)^(-d) := by
      gcongr; exact Real.log_le_rpow_div hp.le he
    _ = (p.val : ℝ)^(e-d) / e := by rw [sub_eq_add_neg, Real.rpow_add hp]; ring

lemma norm_atom_le (p : Nat.Primes) {s : ℂ} {d : ℝ} (hs : d ≤ s.re) :
    ‖atom p s‖ ≤ Real.log p.val * (p.val : ℝ)^(-d) := by
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [atom, norm_mul, norm_real, Real.norm_eq_abs, ← ofReal_natCast p.val,
    norm_cpow_eq_rpow_re_of_pos hp, neg_re]
  exact mul_le_mul (abs_coeff_le p) (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.prop.one_le) (neg_le_neg hs)) (by positivity)
    (Real.log_nonneg (by exact_mod_cast p.prop.one_le))

/-- Honest complex derivative of the ordinary prime series, with log-weighted output. -/
theorem primeSeries_hasDerivAt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt primeSeries (-series s) s := by
  obtain ⟨d,hd,hds⟩ := exists_between hs
  let U := {z : ℂ | d < z.re}
  have hder (p : Nat.Primes) (z : ℂ) (_hz : z ∈ U) :
      HasDerivAt (primeAtom p) (-atom p z) z := by
    have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have h := (((hasDerivAt_id z).neg.const_cpow (Or.inl hp)).const_mul (primeCoeff p.val : ℂ))
    convert h using 1
    · rfl
    · simp only [atom, coeff, ofReal_mul, ofReal_log (Nat.cast_nonneg _), ofReal_natCast, Pi.neg_apply, id_eq]; ring
  have h := hasDerivAt_tsum_of_isPreconnected (summable_log_powers hd)
    (t := U) (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt d).isPreconnected
    hder (fun p z hz ↦ (norm_neg _).le.trans (norm_atom_le p (le_of_lt hz)))
    (y₀ := s) hds (primeSeries_summable hs) hds
  change HasDerivAt (fun z ↦ ∑' p, primeAtom p z) (-series s) s
  simpa only [tsum_neg, series] using! h

/-- Initial Euler identity with denominators cleared: valid for the actual beta function. -/
theorem beta_deriv_eq_weighted {s : ℂ} (hs : 1 < s.re) :
    deriv chi4.LFunction s = chi4.LFunction s * (deriv eulerRemainder s - series s) := by
  have he : chi4.LFunction =ᶠ[𝓝 s] fun z ↦ exp (primeSeries z + eulerRemainder z) := by
    filter_upwards [continuous_re.continuousAt.eventually (eventually_gt_nhds hs)] with z hz
    exact beta_eq_exp_primeSeries hz
  have hd := ((primeSeries_hasDerivAt hs).add
    (eulerRemainder_analyticAt (by linarith)).differentiableAt.hasDerivAt).cexp.deriv
  simp only [Pi.add_apply] at hd
  rw [he.deriv_eq, hd, ← beta_eq_exp_primeSeries hs]; ring

end Fujii.WeightedHistory
