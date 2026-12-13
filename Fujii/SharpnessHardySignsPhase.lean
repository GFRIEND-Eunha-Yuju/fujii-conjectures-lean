import Fujii.SharpnessPairCatalogAssembly
import Fujii.EffectiveBetaLine

/-! # The relative Hardy phase on each catalog bracket

The completed beta function is real on the critical line. The real part of the Hermitian
product of two endpoint values therefore recovers the sign of the Hardy product whenever
the change in the conductor-four theta angle lies in `(-π/2, π/2)`.
-/
noncomputable section
open Complex Set
open scoped ComplexConjugate
open Fujii.SharpnessZeroCatalog
open Fujii.SharpnessFine.PairBounds
namespace Fujii.SharpnessHardySigns

/-- The actual complex beta value at ordinate `t` on the critical line. -/
abbrev lineValue (t : ℝ) : ℂ := chi4.LFunction (vertical (1 / 2) t)

/-- Remove the real Hardy rotation using its fixed branch. -/
theorem lineValue_eq (t : ℝ) : lineValue t =
    (betaHardy t : ℂ) * Complex.exp (-((betaTheta t : ℂ) * I)) := by
  rw [ofReal_betaHardy, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- A single inner product pairs the two endpoints. Only the phase difference enters. -/
theorem endpoint_dot (lo hi : ℝ) : (lineValue lo * conj (lineValue hi)).re =
    betaHardy lo * betaHardy hi * Real.cos (betaTheta hi - betaTheta lo) := by
  rw [lineValue_eq lo, lineValue_eq hi, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have h : conj (-((betaTheta hi : ℂ) * I)) = (betaTheta hi : ℂ) * I := by simp
  rw [h, mul_mul_mul_comm, ← Complex.exp_add,
    show -((betaTheta lo : ℂ) * I) + (betaTheta hi : ℂ) * I =
      ((betaTheta hi - betaTheta lo : ℝ) : ℂ) * I by push_cast; ring,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_re]
  simp

private def gammaArg (t : ℝ) : ℂ := vertical (3 / 4) (t / 2)

private lemma digamma_bound {t : ℝ} (ht : t ∈ Icc 0 1127) : ‖digamma (gammaArg t)‖ ≤ 1132 := by
  let z := gammaArg t
  have hz : z.re = 3 / 4 := by simp [z, gammaArg]
  have hrec := Complex.digamma_apply_add_one z (fun n e ↦ by
    have h := congrArg Complex.re e
    simp only [neg_re, natCast_re, hz] at h
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have hshift := EffectiveMangoldt.norm_digamma_le_euler_add (z := z+1) (by norm_num [hz])
  rw [add_sub_cancel_right] at hshift
  have hinv : ‖z⁻¹‖ ≤ 2 := by
    have h := Complex.re_le_norm z
    rw [hz] at h
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  have hnorm : ‖z‖ ≤ 3 / 4 + t / 2 := by
    apply (Complex.norm_le_abs_re_add_abs_im z).trans_eq
    have hti : z.im = t / 2 := by simp [z, gammaArg]
    rw [hz, hti, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4), abs_of_nonneg (div_nonneg ht.1 (by norm_num))]
  change ‖digamma z‖ ≤ _
  calc ‖digamma z‖ = ‖digamma (z+1) - z⁻¹‖ := by rw [hrec, add_sub_cancel_right]
       _ ≤ ‖digamma (z+1)‖ + ‖z⁻¹‖ := norm_sub_le ..
       _ ≤ 1132 := by linarith only [hinv, hshift, hnorm, ht.2, Real.eulerMascheroniConstant_lt_two_thirds]

private def thetaSlope (t : ℝ) : ℝ :=
  Real.log (4 / Real.pi) / 2 + (digamma (gammaArg t) * (I / 2)).im

private lemma hasDerivAt_theta (t : ℝ) : HasDerivAt betaTheta (thetaSlope t) t := by
  have ha : HasDerivAt (fun z : ℂ ↦ 3 / 4 + z / 2 * I) (I / 2) (t : ℂ) := by
    convert ((((hasDerivAt_id' (t : ℂ)).div_const 2).mul_const I).const_add (3 / 4 : ℂ)) using 1
    ring
  have hg := (hasDerivAt_logGamma_digamma (z := gammaArg t) (by norm_num [gammaArg]))
  have harg : (3/4:ℂ) + (t:ℂ) / 2 * I = gammaArg t := by simp [gammaArg, vertical]
  rw [← harg] at hg
  have hc := (hg.comp (t : ℂ) ha).comp_ofReal
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hlin := ((hasDerivAt_id' t).const_mul (Real.log (4 / Real.pi))).div_const 2
  unfold betaTheta
  simpa only [thetaSlope, gammaArg, vertical, Function.comp_def, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.imCLM_apply, mul_one] using hlin.fun_add him

private lemma thetaSlope_bound {t : ℝ} (ht : t ∈ Icc 0 1127) : ‖thetaSlope t‖ ≤ 600 := by
  have hx : 1 ≤ 4 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hu : 4 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)
  have hab := Complex.abs_im_le_norm (digamma (gammaArg t) * (I / 2))
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat] at hab
  unfold thetaSlope
  apply (norm_add_le ..).trans
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hx) (by norm_num))]
  linarith only [hab, digamma_bound ht, hl, hu]

/-- A uniform derivative bound for theta differences on the entire height window. -/
theorem theta_variation {lo hi : ℝ} (hlo : lo ∈ Icc 0 1127) (hhi : hi ∈ Icc 0 1127) :
    |betaTheta hi - betaTheta lo| ≤ 600 * |hi - lo| :=
  (convex_Icc (0:ℝ) 1127).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_theta t).hasDerivWithinAt) (fun _ ht ↦ thetaSlope_bound ht) hlo hhi

/-- Exactly five dyadic units separate the two endpoints in each precision class. -/
theorem catalog_width (i : Fin 1000) : catalogHi i - catalogLo i = 5 / bracketDen (focusAt i) := by
  simp only [catalogHi, catalogLo, Int.cast_add, Int.cast_ofNat, ← sub_div]; ring

/-- Both endpoint rotations have positive real overlap, including the coarser 838 brackets. -/
theorem catalog_cos_pos (i : Fin 1000) : 0 < Real.cos (betaTheta (catalogHi i) - betaTheta (catalogLo i)) := by
  obtain ⟨h4, hlt, hh⟩ := catalog_endpoint_bounds i
  have h := theta_variation (lo := catalogLo i) (hi := catalogHi i) ⟨by linarith, hlt.le.trans hh⟩
    ⟨by linarith, hh⟩
  rw [abs_of_pos (sub_pos.mpr hlt), catalog_width] at h
  have hd : (3000 : ℝ) < bracketDen (focusAt i) := by
    change ((3000 : ℤ) : ℝ) < _
    exact_mod_cast (show (3000 : ℤ) < bracketDen (focusAt i) from by
      cases focusAt i <;> decide +kernel)
  have hu : 600 * (5 / (bracketDen (focusAt i) : ℝ)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ (bracketDen_pos _)]
    linarith
  have hs := abs_lt.mp (lt_of_le_of_lt h hu)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hs.1, Real.pi_gt_three],
    by linarith only [hs.2, Real.pi_gt_three]⟩

private theorem weighted_neg_iff (x p z : ℝ) (hp : 0 < p) (hz : z = x * p) : x < 0 ↔ z < 0 := by
  subst z
  constructor
  · exact fun h ↦ mul_neg_of_neg_of_pos h hp
  · exact fun h ↦ lt_of_not_ge fun hn ↦ h.not_ge (mul_nonneg hn hp.le)

/-- Exact sign equivalence at the fixed endpoints. -/
theorem catalog_sign_iff (i : Fin 1000) : betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0 ↔
    (lineValue (catalogLo i) * conj (lineValue (catalogHi i))).re < 0 :=
  weighted_neg_iff _ _ _ (catalog_cos_pos i) (endpoint_dot (catalogLo i) (catalogHi i))

end Fujii.SharpnessHardySigns
