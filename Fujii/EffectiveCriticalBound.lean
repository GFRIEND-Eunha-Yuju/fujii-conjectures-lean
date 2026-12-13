import Fujii.EffectiveTranslatedZeros
import Fujii.EffectiveDisplacedLine
import Fujii.EffectiveMangoldt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Integration of the order-one translated residues in the effective Mangoldt estimate. -/
noncomputable section
open MeasureTheory Set
namespace Fujii.EffectiveMangoldt

private lemma norm_translatedResidue (hRH : RH4) (a u y : ℝ) (ρ : StripZero) :
    ‖translatedResidue a u y ρ‖ = Real.exp ((1/2-u)*y) *
      ((zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u)‖) := by
  simp only [translatedResidue, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_exp,
    Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    re_stripZero hRH]
  ring

/-- The entire residue series is continuous on the closed translation interval,
by a summable majorant independent of `u`. The phase parameter can be any real number. -/
theorem continuousOn_translatedResidue_sum (hRH : RH4) {a : ℝ} (ha : 10 ≤ a) (y : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ∑' ρ, translatedResidue a u y ρ) (Icc (0:ℝ) 2) := by
  let mass (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) / ρ.val.im^2
  let base (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a ρ.val‖
  have hz : (0 : ℝ) ∈ Icc (0:ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hb : Summable base := (translatedResidue_absSummable hRH ha hz 0).congr fun ρ ↦ by
    simp only [norm_translatedResidue hRH, Complex.ofReal_zero, sub_zero, mul_zero,
      Real.exp_zero, one_mul, base]
  have hm : Summable mass := (zero_inverse_sq_mass hRH).1
  have hs := (hb.add (hm.mul_left 5)).mul_left (Real.exp (2*|y|))
  refine continuousOn_tsum (f := fun ρ u ↦ translatedResidue a u y ρ) ?_ hs ?_
  · intro ρ u hu
    have ha₀ : 0 < a := by linarith
    have hr : -1 < ((ρ.val-(u:ℂ))/(a:ℂ)).re := by
      rw [Complex.div_ofReal_re, Complex.sub_re, re_stripZero hRH, Complex.ofReal_re]
      exact (lt_div_iff₀ ha₀).mpr (by linarith only [ha, hu.2])
    have harg : ContinuousAt (fun t : ℝ ↦ ρ.val - (t:ℂ)) u := by fun_prop
    have hsym := (continuedSymbol_deriv_recurrence (translated_zero_ne hRH ρ u) hr).1.continuousAt.comp
      (f := fun t : ℝ ↦ ρ.val - (t:ℂ)) harg
    exact ((continuousAt_const.mul hsym).mul ((harg.mul_const (y:ℂ)).cexp)).continuousWithinAt
  · intro ρ u hu
    have harg : |1/2-u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have he : Real.exp ((1/2-u)*y) ≤ Real.exp (2*|y|) := Real.exp_le_exp.mpr <| calc
      _ ≤ |(1/2-u)*y| := le_abs_self _
      _ ≤ _ := (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right harg (abs_nonneg _))
    have hdiff := translated_symbol_sub_le hRH ha hu ρ
    have hcoeff : ‖continuedSymbol a (ρ.val-u)‖ ≤ ‖continuedSymbol a ρ.val‖ + 5 / ρ.val.im^2 := by
      have ht := (norm_sub_norm_le (continuedSymbol a (ρ.val-u)) (continuedSymbol a ρ.val)).trans hdiff
      have hmul := mul_le_mul_of_nonneg_left hu.2 (show (0:ℝ) ≤ (5/2)/ρ.val.im^2 by positivity)
      have h := ht.trans hmul
      rw [show (5/2)/ρ.val.im^2 * 2 = 5/ρ.val.im^2 by ring] at h
      linarith only [h]
    rw [norm_translatedResidue hRH]
    apply mul_le_mul he _ (by positivity) (Real.exp_pos _).le
    calc _ ≤ (zeroMultiplicity ρ : ℝ) * (‖continuedSymbol a ρ.val‖ + 5 / ρ.val.im^2) :=
            mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
         _ = _ := by change _ = base ρ + 5 * mass ρ; dsimp only [base, mass]; ring

private lemma damping_first_moment {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-y*u)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), u * Real.exp (-y*u)) = 1/y^2 := by
  constructor
  · simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < 1) (p:=1) one_pos hy
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hy
    norm_num only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, Real.rpow_two, Real.Gamma_two,
      mul_one, neg_mul, div_pow, one_pow] at h
    simpa only [neg_mul] using h

private lemma affine_damping_integral_le {y b c : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∫ u in (0:ℝ)..2, Real.exp (-y*u) * (b+c*u)) ≤ b/y + c/y^2 := by
  let w (u : ℝ) := b * Real.exp (-y*u) + c * (u * Real.exp (-y*u))
  have h₀ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0
  obtain ⟨h₁, hm⟩ := damping_first_moment hy
  have hi : IntegrableOn w (Ioi 0) := (h₀.const_mul b).add (h₁.const_mul c)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] w := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    exact add_nonneg (mul_nonneg hb (Real.exp_pos _).le) (mul_nonneg hc (mul_nonneg hu.le (Real.exp_pos _).le))
  rw [show (fun u : ℝ ↦ Real.exp (-y*u) * (b+c*u)) = w from funext fun u ↦ by dsimp [w]; ring,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  have hsub : Ioc (0:ℝ) 2 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  apply (setIntegral_mono_set hi hnon (.of_forall fun _ hx ↦ hsub hx)).trans_eq
  simp only [w, integral_add (h₀.const_mul b) (h₁.const_mul c), integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hy), mul_zero, Real.exp_zero, neg_div_neg_eq, hm]
  ring

/-- The integrated signed residue bound, including the first moment of the translation
error. The estimate already holds for every scale `X > 1`. -/
theorem integrated_translatedResidue_sum_re_le (hRH : RH4) {a X : ℝ} (ha : 10 ≤ a) (hX : 1 < X) :
    (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u (Real.log X) ρ).re ≤
      Real.sqrt X / Real.log X * (max (EffectiveAssembly.oscillation a (Real.log X)) 0 +
        0.44 / Real.log X) := by
  let y := Real.log X
  let b := max (EffectiveAssembly.oscillation a y) 0
  have hy : 0 < y := Real.log_pos hX
  have hab : (0:ℝ) ≤ 2 := by norm_num
  have hsum := continuousOn_translatedResidue_sum hRH ha y
  have hi := hsum.intervalIntegrable_of_Icc (μ:=volume) hab
  have hre := (Complex.continuous_re.comp_continuousOn hsum).intervalIntegrable_of_Icc (μ:=volume) hab
  have hscale : Real.exp (y/2) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans hX)]
    dsimp only [y]; congr 1; ring
  let w (u : ℝ) := Real.sqrt X * (Real.exp (-y*u) * (b+0.44*u))
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hp (u : ℝ) (hu : u ∈ Icc 0 2) : (∑' ρ, translatedResidue a u y ρ).re ≤ w u := by
    apply (translatedResidue_sum_re_le hRH ha hu y).trans_eq
    dsimp only [w,b]; rw [← hscale, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h := intervalIntegral.integral_mono_on hab hre (hw.intervalIntegrable ..) hp
  change (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u y ρ).re ≤ Real.sqrt X / y * (b + 0.44/y)
  have hre_int : (∫ u in (0:ℝ)..2, (∑' ρ, translatedResidue a u y ρ).re) =
      (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u y ρ).re := intervalIntegral.intervalIntegral_re hi
  rw [← hre_int]
  apply h.trans
  dsimp only [w]
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (affine_damping_integral_le hy (le_max_right _ 0) (by norm_num : (0:ℝ) ≤ 0.44)) (Real.sqrt_nonneg X)).trans_eq
  dsimp only [b]; ring

private lemma integral_shift_re {f line pole zeros : ℝ → ℂ}
    (hl : IntervalIntegrable line volume 0 2) (hp : IntervalIntegrable pole volume 0 2)
    (hz : IntervalIntegrable zeros volume 0 2)
    (he : ∀ u ∈ Icc (0:ℝ) 2, f u = line u + pole u + zeros u) :
    (∫ u in (0:ℝ)..2, f u).re - (∫ u in (0:ℝ)..2, (pole u).re) =
      (∫ u in (0:ℝ)..2, line u).re + (∫ u in (0:ℝ)..2, zeros u).re := by
  have hp_re : (∫ u in (0:ℝ)..2, (pole u).re) = (∫ u in (0:ℝ)..2, pole u).re :=
    intervalIntegral.intervalIntegral_re hp
  have hfun : EqOn f (fun u ↦ line u + pole u + zeros u) (uIcc 0 2) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]; exact he
  have htotal := intervalIntegral.integral_congr (μ:=volume) hfun
  rw [intervalIntegral.integral_add (hl.add hp) hz, intervalIntegral.integral_add hl hp] at htotal
  rw [htotal, hp_re, Complex.add_re, Complex.add_re]; ring

private lemma intervalIntegrable_pole :
    IntervalIntegrable (fun u : ℝ ↦ -logDeriv chi4.LFunction (u:ℂ)) volume 0 2 := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
  intro u hu
  have hn : chi4.LFunction (u:ℂ) ≠ 0 := by
    rcases hu.1.eq_or_lt with he | he
    · subst u; simp [beta_at_zero]
    · exact Complex.ne_zero_of_re_pos (beta_re_pos_of_real_pos he)
  have h := ((analyticAt_beta (u:ℂ)).deriv.div (analyticAt_beta (u:ℂ)) hn).continuousAt.neg
  exact (h.comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-- Removing the integrated pole at zero leaves precisely the integrated displaced line
and the integrated signed zero series. -/
theorem centralWithoutZero_eq_of_shift (hRH : RH4) {a y : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hy : 0 ≤ y) (hshift : ∀ u ∈ Icc (0:ℝ) 2, startingLine a y u =
      VerticalIntegral' (continuedIntegrand a u y) (-u-1/2) - logDeriv chi4.LFunction (u:ℂ) +
        ∑' ρ, translatedResidue a u y ρ) :
    centralWithoutZero a y = (∫ u in (0:ℝ)..2, VerticalIntegral' (continuedIntegrand a u y) (-u-1/2)).re +
      (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u y ρ).re := by
  unfold centralWithoutZero
  refine integral_shift_re (f := startingLine a y)
    (line := fun u ↦ VerticalIntegral' (continuedIntegrand a u y) (-u-1/2))
    (pole := fun u ↦ -logDeriv chi4.LFunction (u:ℂ))
    (zeros := fun u ↦ ∑' ρ, translatedResidue a u y ρ)
    (displacedLine_intervalIntegrable ha ha' hy) intervalIntegrable_pole
    ((continuousOn_translatedResidue_sum hRH ha y).intervalIntegrable_of_Icc (by norm_num)) ?_
  intro u hu; simpa only [sub_eq_add_neg] using hshift u hu

/-- Assemble the real-part estimate from the pointwise contour identity at a fixed scale. -/
theorem mangoldtUpperAt_of_shift (hRH : RH4) {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hX : 1 < X)
    (hshift : ∀ u ∈ Icc (0:ℝ) 2, startingLine a (Real.log X) u =
      VerticalIntegral' (continuedIntegrand a u (Real.log X)) (-u-1/2) - logDeriv chi4.LFunction (u:ℂ) +
        ∑' ρ, translatedResidue a u (Real.log X) ρ) : EffectiveAssembly.MangoldtUpperAt a X := by
  apply mangoldtUpperAt_of_centralWithoutZero (by linarith) (zero_lt_one.trans hX)
  rw [centralWithoutZero_eq_of_shift hRH ha ha' (Real.log_pos hX).le hshift]
  have hline := (Complex.re_le_norm _).trans (integrated_displacedLine_norm_le ha ha' hX)
  linarith only [hline, integrated_translatedResidue_sum_re_le hRH ha hX]

end Fujii.EffectiveMangoldt
