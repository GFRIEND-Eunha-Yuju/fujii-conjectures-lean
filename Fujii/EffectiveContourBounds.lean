import Fujii.EffectiveContourRectangle
import Fujii.ContourBounds

/-! Bounds for the two horizontal sides of the contour in Lemma 2.1. The
canonical beta row controls the full strip, including its negative real parts. -/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
open GBLinnikMajorAnalyticGlobalRow (term)
namespace Fujii.EffectiveMangoldt

private lemma completion_nonzero_of_separation {w : ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ ρ : StripZero, η ≤ ‖w-ρ.val‖) : betaCompletion w ≠ 0 := by
  intro h
  obtain ⟨ρ,rfl⟩ := (betaCompletion_zero_iff w).mp h
  exact hη.not_ge (by simpa using hsep ρ)

/-- Extracting `ρ⁻²` from the canonical summand retains cancellation at large `ρ`. -/
private lemma canonical_term_le {w z : ℂ} {η : ℝ} (hz : z ≠ 0) (hη : 0 < η)
    (hsep : η ≤ ‖w-z‖) : ‖term z w‖ ≤ (‖w‖^2 * (1/η) + ‖w‖) / ‖z‖^2 := by
  have hd : w-z ≠ 0 := norm_pos_iff.mp (hη.trans_le hsep)
  have he : term z w = (w^2/(w-z)-w)/z^2 := by
    unfold term
    field_simp [hz, hd]
    ring
  rw [he, norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (norm_sub_le ..).trans
  rw [norm_div, norm_pow, div_eq_mul_one_div]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hη hsep) (sq_nonneg _)) _

private lemma completion_estimate (hRH : RH4) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {w : ℂ} {η : ℝ}, 0 < η → (∀ ρ : StripZero, η ≤ ‖w-ρ.val‖) →
    ‖logDeriv betaCompletion w‖ ≤ B + (‖w‖^2*(1/η)+‖w‖)*betaZeroMass := by
  obtain ⟨b,hb⟩ := betaCompletion_canonicalLogDeriv
  refine ⟨‖b‖, norm_nonneg _, fun {w η} hη hsep ↦ ?_⟩
  obtain ⟨hs,he⟩ := hb w (completion_nonzero_of_separation hη hsep)
  let k := ‖w‖^2*(1/η)+‖w‖
  have point (ρ : StripZero) : ‖(zeroMultiplicity ρ : ℂ) * term ρ.val w‖ ≤
      k * ((zeroMultiplicity ρ : ℝ)/(1/4 + ρ.val.im^2)) := by
    have hz : ρ.val ≠ 0 := fun h ↦ by have := ρ.property.1; simp [h] at this
    have hd : ‖ρ.val‖^2 = 1/4 + ρ.val.im^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, re_stripZero hRH]; ring
    rw [norm_mul, Complex.norm_natCast]
    calc _ ≤ (zeroMultiplicity ρ : ℝ) * (k/‖ρ.val‖^2) :=
             mul_le_mul_of_nonneg_left (canonical_term_le hz hη (hsep ρ)) (Nat.cast_nonneg _)
         _ = _ := by rw [hd]; ring
  rw [he]
  apply (norm_add_le ..).trans
  apply add_le_add_right
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  have h := hs.norm.tsum_le_tsum point ((betaZeroMass_hasSum_completed hRH).summable.mul_left k)
  simpa only [tsum_mul_left, betaZeroMass, k] using h

/-- Conversion from the normalized completion, valid down to (but excluding) the first
trivial zero. The factor `4^(w/2)` contributes `log 4 / 2`. -/
private lemma beta_decompose {w : ℂ} (hw : -1 < w.re) (hn : betaCompletion w ≠ 0) :
    logDeriv chi4.LFunction w = logDeriv betaCompletion w - Complex.log 4 / 2 -
      (-Complex.log (Real.pi:ℂ) + digamma ((w+1)/2)) / 2 := by
  have odd : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]; norm_num
  have hc : chi4.completedLFunction w ≠ 0 := fun h ↦ hn (by
    change (4:ℂ)^(w/2)*chi4.completedLFunction w = 0; rw [h,mul_zero])
  have hgR : Gammaℝ (w+1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hg : chi4.gammaFactor w ≠ 0 := by rwa [odd.gammaFactor_def]
  have hd := (differentiable_Gammaℝ_inv (w+1)).inv (inv_ne_zero hgR)
  change DifferentiableAt ℂ (fun s : ℂ ↦ ((Gammaℝ s)⁻¹)⁻¹) (w+1) at hd
  have hdg : DifferentiableAt ℂ chi4.gammaFactor w := by
    rw [funext odd.gammaFactor_def]
    exact (show DifferentiableAt ℂ Gammaℝ (w+1) by simpa only [inv_inv] using hd).comp w
      (differentiableAt_id.add_const 1)
  have hdc := DirichletCharacter.differentiable_completedLFunction chi4_ne_one w
  have hpow := ((hasDerivAt_id w).div_const (2:ℂ)).const_cpow (Or.inl (by norm_num : (4:ℂ) ≠ 0))
  simp only [id_eq] at hpow
  have hpn : (4:ℂ)^(w/2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hp : logDeriv (fun z : ℂ ↦ (4:ℂ)^(z/2)) w = Complex.log 4 / 2 := by
    rw [logDeriv_apply, hpow.deriv]
    exact (div_eq_iff hpn).mpr (by ring)
  have hcomp : logDeriv betaCompletion w = Complex.log 4/2 + logDeriv chi4.completedLFunction w := by
    change logDeriv (fun z : ℂ ↦ (4:ℂ)^(z/2)*chi4.completedLFunction z) w = _
    rw [logDeriv_fun_mul w hpn hc hpow.differentiableAt hdc, hp]
  have hfun : chi4.LFunction = fun z ↦ chi4.completedLFunction z / chi4.gammaFactor z :=
    funext fun z ↦ chi4.LFunction_eq_completed_div_gammaFactor z (.inr (by decide))
  rw [hfun, logDeriv_fun_div w hc hg hdc hdg, hcomp,
    GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma hg, ite_eq_right odd.not_even]
  ring

private lemma digamma_estimate {w : ℂ} (hw : -1/2 ≤ w.re) :
    ‖digamma ((w+1)/2)‖ ≤ |Real.eulerMascheroniConstant| + ‖w‖ + 5 := by
  let z : ℂ := (w+1)/2
  have hz : 1/4 ≤ z.re := by simp [z]; linarith
  have hinv : ‖z⁻¹‖ ≤ 4 := by
    have hp := hz.trans (Complex.re_le_norm z)
    rw [norm_inv, inv_eq_one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr (by linarith)
  have hd := norm_digamma_le_euler_add (z := z+1) (by simp; linarith)
  rw [add_sub_cancel_right] at hd
  have hrec := Complex.digamma_apply_add_one z (fun n e ↦ by
    have h := congrArg Complex.re e; simp only [neg_re,natCast_re] at h
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hz' : ‖z‖ ≤ (‖w‖+1)/2 := by
    simp only [z,norm_div,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le ..).trans_eq (by rw [norm_one])) (by norm_num)
  calc ‖digamma z‖ = ‖digamma (z+1) - z⁻¹‖ := by rw [hrec,add_sub_cancel_right]
       _ ≤ ‖digamma (z+1)‖ + ‖z⁻¹‖ := norm_sub_le ..
       _ ≤ _ := by linarith only [hd, hinv, hz', le_abs_self Real.eulerMascheroniConstant]

private def archConstant := ‖Complex.log 4‖ + ‖Complex.log (Real.pi:ℂ)‖ +
  |Real.eulerMascheroniConstant| + 5

private lemma beta_norm_estimate {w : ℂ} (hw : -1/2 ≤ w.re) (hn : betaCompletion w ≠ 0) :
    ‖logDeriv chi4.LFunction w‖ ≤ ‖logDeriv betaCompletion w‖ + archConstant + ‖w‖ := by
  rw [beta_decompose (by linarith) hn]
  apply (norm_sub_le ..).trans
  have hleft := norm_sub_le (logDeriv betaCompletion w) (Complex.log 4 / 2)
  have hright := norm_add_le (-Complex.log (Real.pi:ℂ)) (digamma ((w+1)/2))
  simp only [norm_div, Complex.norm_ofNat, norm_neg] at hleft hright ⊢
  dsimp only [archConstant]
  linarith only [hleft,hright,digamma_estimate hw,norm_nonneg (Complex.log 4),
    norm_nonneg (Complex.log (Real.pi:ℂ)), abs_nonneg Real.eulerMascheroniConstant, norm_nonneg w]

/-- A single polynomial bound on a separated horizontal side for `-1/2 ≤ Re w ≤ 4`. -/
theorem effectiveContour_beta_bound (hRH : RH4) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ t η : ℝ}, σ ∈ Icc (-(1/2:ℝ)) 4 → 0 < η →
      1/η ≤ D*(1+|t|) → (∀ ρ : StripZero, η ≤ ‖vertical σ t-ρ.val‖) →
      ‖logDeriv chi4.LFunction (vertical σ t)‖ ≤ C*(1+|t|)^3 := by
  obtain ⟨B,hB,hb⟩ := completion_estimate hRH
  have hm : 0 ≤ betaZeroMass := tsum_nonneg (fun _ ↦ by positivity)
  have hA : 0 ≤ archConstant := by unfold archConstant; positivity
  refine ⟨B+(16*D+4)*betaZeroMass+archConstant+4, by positivity,
    fun {σ t η} hσ hη hg hs ↦ ?_⟩
  let R : ℝ := 1+|t|
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg t]
  have hRpos : 0 ≤ R := zero_le_one.trans hR
  have hR₃ : R ≤ R^3 := by simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ 3)
  have hw : ‖vertical σ t‖ ≤ 4*R := by
    have hs' : |σ| ≤ 4 := abs_le.mpr ⟨by linarith [hσ.1],hσ.2⟩
    have h := Complex.norm_le_abs_re_add_abs_im (vertical σ t)
    rw [vertical_re,vertical_im] at h
    dsimp [R]; linarith only [h,hs',abs_nonneg t]
  have hk : ‖vertical σ t‖^2*(1/η)+‖vertical σ t‖ ≤ (16*D+4)*R^3 := by
    have hp := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 2) hg (by positivity) (sq_nonneg (4*R))
    calc _ ≤ (4*R)^2*(D*R)+4*R^3 := add_le_add hp (hw.trans (by gcongr))
         _ = _ := by ring
  apply (beta_norm_estimate (by rw [vertical_re]; linarith [hσ.1]) (completion_nonzero_of_separation hη hs)).trans
  have hc := (hb hη hs).trans (add_le_add_right (mul_le_mul_of_nonneg_right hk hm) B)
  have hOne := one_le_pow₀ (n := 3) hR
  have hB' := le_mul_of_one_le_right hB hOne
  have hA' := le_mul_of_one_le_right hA hOne
  have hw' := hw.trans (mul_le_mul_of_nonneg_left hR₃ (by norm_num : (0:ℝ) ≤ 4))
  change _ ≤ (B+(16*D+4)*betaZeroMass+archConstant+4)*R^3
  linarith only [hc,hB',hA',hw']

end Fujii.EffectiveMangoldt
