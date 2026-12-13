import Fujii.EffectiveZeroSlope
import Fujii.BetaZeroMassBound
import Fujii.EffectiveAssembly

/-! Effective horizontal translation of the order-one coefficients in Lemma 2.1. -/
noncomputable section
open Complex Set
namespace Fujii.EffectiveMangoldt

/-- A single zero, counted with its analytic order, bounds its own ordinate from below. -/
theorem zero_ordinate_sq_gt (hRH : RH4) (ρ : StripZero) : 23/4 < ρ.val.im^2 := by
  have h := (betaZeroMass_hasSum_completed hRH).summable.le_tsum ρ (fun z _ ↦ by positivity)
  change (zeroMultiplicity ρ : ℝ) / (1/4 + ρ.val.im^2) ≤ betaZeroMass at h
  have hp : 0 < 1/4 + ρ.val.im^2 := by positivity
  have hm : (1 : ℝ) ≤ zeroMultiplicity ρ := by exact_mod_cast zeroMultiplicity_pos ρ
  linarith only [(div_lt_iff₀ hp).mp (h.trans_lt (betaZeroMass_lt_one_sixth hRH)),hm]

private lemma inv_sq_point (hRH : RH4) (ρ : StripZero) :
    (zeroMultiplicity ρ : ℝ)/ρ.val.im^2 ≤ (24/23) * ((zeroMultiplicity ρ : ℝ)/(1/4 + ρ.val.im^2)) := by
  have h := zero_ordinate_sq_gt hRH ρ
  have hp : 0 < ρ.val.im^2 := by linarith
  calc _ = (zeroMultiplicity ρ : ℝ) * (1 / ρ.val.im^2) := by ring
       _ ≤ (zeroMultiplicity ρ : ℝ) * ((24/23) / (1/4 + ρ.val.im^2)) := by
         apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
         exact (div_le_div_iff₀ hp (by positivity)).mpr (by linarith only [h])
       _ = _ := by ring

/-- The inverse-square mass includes both ordinates and every multiplicity. -/
theorem zero_inverse_sq_mass (hRH : RH4) :
    Summable (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ)/ρ.val.im^2) ∧
    (∑' ρ : StripZero, (zeroMultiplicity ρ : ℝ)/ρ.val.im^2) ≤ (24/23) * betaZeroMass := by
  have hs := (betaZeroMass_hasSum_completed hRH).summable.mul_left (24/23 : ℝ)
  have ht := hs.of_nonneg_of_le (fun ρ ↦ by positivity) (inv_sq_point hRH)
  exact ⟨ht, (ht.tsum_le_tsum (inv_sq_point hRH) hs).trans_eq (tsum_mul_left ..)⟩

lemma translated_zero_ne (hRH : RH4) (ρ : StripZero) (u : ℝ) : ρ.val - (u:ℂ) ≠ 0 := by
  intro h
  have hi : ρ.val.im = 0 := by simpa using congrArg Complex.im h
  have hh := zero_ordinate_sq_gt hRH ρ
  norm_num [hi] at hh

private lemma slope_along_zero (hRH : RH4) {a v : ℝ} (ha : 10 ≤ a) (hv : v ∈ Icc (0:ℝ) 2)
    (ρ : StripZero) : DifferentiableAt ℂ (continuedSymbol a) (ρ.val-v) ∧
      ‖deriv (continuedSymbol a) (ρ.val-v)‖ ≤ (5/2) / ρ.val.im^2 := by
  let p : ℂ := ρ.val - v
  have hA : 0 < a := by linarith
  have hr : (p/(a:ℂ)).re = (1/2-v)/a := by simp [p,Complex.div_ofReal_re,re_stripZero hRH]
  have hl : -(3/20) ≤ (p/(a:ℂ)).re := by rw [hr]; exact (le_div_iff₀ hA).mpr (by linarith [hv.2])
  have hu : (p/(a:ℂ)).re ≤ 1/20 := by rw [hr]; exact (div_le_iff₀ hA).mpr (by linarith [hv.1])
  have hn := continuedSymbol_scaled_deriv_le (translated_zero_ne hRH ρ v) hl hu
  rw [norm_mul,norm_pow] at hn
  have hi : |ρ.val.im| ≤ ‖p‖ := by simpa [p] using Complex.abs_im_le_norm p
  have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hi'
  refine ⟨(continuedSymbol_deriv_recurrence (translated_zero_ne hRH ρ v) (by linarith only [hl])).1,?_⟩
  apply (le_div_iff₀ (lt_trans (by norm_num) (zero_ordinate_sq_gt hRH ρ))).mpr
  rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hi' (norm_nonneg _)).trans hn

/-- Per-zero mean-value estimate along the whole segment `ρ - [0,2]`. -/
theorem translated_symbol_sub_le (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2)
    (ρ : StripZero) : ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖ ≤ (5/2)/ρ.val.im^2 * u := by
  let f (v : ℝ) := continuedSymbol a (ρ.val-v)
  let d (v : ℝ) := -deriv (continuedSymbol a) (ρ.val-v)
  have hd (v : ℝ) (hv : v ∈ Icc (0:ℝ) 2) : HasDerivAt f (d v) v := by
    have h := ((slope_along_zero hRH ha hv ρ).1.hasDerivAt.comp (v:ℂ) ((hasDerivAt_id (v:ℂ)).const_sub ρ.val)).comp_ofReal
    simpa [f,d,Function.comp_def] using h
  have h := (convex_Icc (0:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv ↦ (hd v hv).hasDerivWithinAt)
    (fun v hv ↦ (norm_neg _).trans_le (slope_along_zero hRH ha hv ρ).2)
    (show (0:ℝ) ∈ Icc 0 2 by constructor <;> norm_num) hu
  simpa only [f,ofReal_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hu.1] using h

/-- Absolute convergence and explicit total error of freezing the Mellin coefficients at `u=0`. -/
theorem translated_symbol_mass_le (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) :
    let e (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖
    Summable e ∧ ∑' ρ, e ρ ≤ (10/23)*u := by
  dsimp only
  let c := (5/2)*u
  have hc : 0 ≤ c := mul_nonneg (by norm_num) hu.1
  have hs := (zero_inverse_sq_mass hRH).1.mul_left c
  have he (ρ : StripZero) : (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖ ≤
      c * ((zeroMultiplicity ρ : ℝ)/ρ.val.im^2) :=
    (mul_le_mul_of_nonneg_left (translated_symbol_sub_le hRH ha hu ρ) (Nat.cast_nonneg _)).trans_eq (by dsimp [c]; ring)
  have ht := hs.of_nonneg_of_le (fun _ ↦ by positivity) he
  refine ⟨ht,(ht.tsum_le_tsum he hs).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (zero_inverse_sq_mass hRH).2 hc).trans
  have h := mul_le_mul_of_nonneg_left (betaZeroMass_lt_one_sixth hRH).le (by dsimp [c]; positivity [hu.1] : 0 ≤ c*(24/23))
  dsimp only [c] at h ⊢; linarith only [h]

/-- Signed residue of a translated strip zero, including its analytic multiplicity. -/
def translatedResidue (a u y : ℝ) (ρ : StripZero) : ℂ :=
  -(zeroMultiplicity ρ : ℂ) * continuedSymbol a (ρ.val-u) * Complex.exp ((ρ.val-u)*y)

private def phased (a u y : ℝ) (ρ : StripZero) : ℂ :=
  -(zeroMultiplicity ρ : ℂ) * continuedSymbol a (ρ.val-u) * Complex.exp (I*(ρ.val.im:ℂ)*y)

private lemma phased_zero_summable {a : ℝ} (ha : 0 < a) (hRH : RH4) (y : ℝ) : Summable (phased a 0 y) := by
  apply Summable.of_norm
  apply (betaZero_symbol_norm_summable hRH ha (r:=1) one_pos (σ:=1/2) (by norm_num)).congr
  intro ρ
  have he : vertical (1/2) ρ.val.im = ρ.val := Complex.ext (by simp [re_stripZero hRH]) (by simp)
  rw [he]
  simp [phased,continuedSymbol_eq_mellinSymbol ha ρ.property.1,norm_zeroPhase]

private lemma phased_sub_norm (a u y : ℝ) (ρ : StripZero) : ‖phased a u y ρ - phased a 0 y ρ‖ =
    (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖ := by
  simp only [phased,ofReal_zero,sub_zero,← sub_mul,← mul_sub,norm_mul,norm_neg,norm_natCast,norm_zeroPhase,mul_one]

private lemma phased_sub_summable (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    Summable (fun ρ ↦ ‖phased a u y ρ - phased a 0 y ρ‖) :=
  (translated_symbol_mass_le hRH ha hu).1.congr fun ρ ↦ (phased_sub_norm a u y ρ).symm

private lemma residue_factor (hRH : RH4) (a u y : ℝ) (ρ : StripZero) :
    translatedResidue a u y ρ = (Real.exp ((1/2-u)*y) : ℂ) * phased a u y ρ := by
  have he : ρ.val-(u:ℂ) = ((1/2-u:ℝ):ℂ) + I*(ρ.val.im:ℂ) := Complex.ext (by simp [re_stripZero hRH]) (by simp)
  have hexp : (ρ.val-(u:ℂ))*(y:ℂ) = (((1/2-u)*y:ℝ):ℂ) + I*(ρ.val.im:ℂ)*y := by
    rw [he, Complex.ofReal_mul, add_mul]
  rw [translatedResidue, phased, hexp, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem translatedResidue_absSummable (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    Summable fun ρ ↦ ‖translatedResidue a u y ρ‖ := by
  have hs := (phased_sub_summable hRH ha hu y).of_norm.add (phased_zero_summable (by linarith : 0 < a) hRH y)
  have ht : Summable (phased a u y) := hs.congr fun ρ ↦ sub_add_cancel ..
  simpa only [residue_factor hRH, norm_mul] using ht.norm.mul_left ‖(Real.exp ((1/2-u)*y):ℂ)‖

/-- The oscillation in `EffectiveAssembly` has the sign of the residues in the contour shift. -/
theorem translatedResidue_sum_re_le (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    (∑' ρ, translatedResidue a u y ρ).re ≤ Real.exp ((1/2-u)*y) * (max (EffectiveAssembly.oscillation a y) 0 + 0.44*u) := by
  have hA : 0 < a := by linarith
  let err (ρ : StripZero) := phased a u y ρ - phased a 0 y ρ
  have hE : Summable (fun ρ ↦ ‖err ρ‖) := phased_sub_summable hRH ha hu y
  have h0 : (∑' ρ, phased a 0 y ρ).re = EffectiveAssembly.oscillation a y := by
    have hc (ρ : StripZero) : continuedSymbol a ρ.val = Complex.Gamma (ρ.val / (a:ℂ)) / (a:ℂ) :=
      (continuedSymbol_eq_mellinSymbol hA ρ.property.1).trans (mellinSymbol_one hA ρ.property.1)
    simp only [phased, ofReal_zero, sub_zero, hc, neg_mul, tsum_neg, Complex.neg_re, EffectiveAssembly.oscillation]
  have hsum : (∑' ρ, phased a u y ρ) = (∑' ρ, err ρ) + ∑' ρ, phased a 0 y ρ := by
    rw [← hE.of_norm.tsum_add (phased_zero_summable hA hRH y)]; simp [err]
  simp_rw [residue_factor hRH,tsum_mul_left,Complex.re_ofReal_mul,hsum,Complex.add_re,h0]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := (Complex.re_le_norm (∑' ρ, err ρ)).trans (norm_tsum_le_tsum_norm hE)
  simp only [err,phased_sub_norm] at h
  linarith only [h.trans (translated_symbol_mass_le hRH ha hu).2,le_max_left (EffectiveAssembly.oscillation a y) 0,hu.1]

end Fujii.EffectiveMangoldt
