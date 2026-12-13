import Fujii.ZeroDensityBridge
import Fujii.ExplicitFormulaBridge
import Fujii.BetaZeroMassGBLinnikMajorAnalyticHadamardOrder
import Fujii.BetaZeroMassGBLinnikMajorAnalyticCanonicalProduct
import Fujii.BetaZeroMassHadamardGeneralFactorization
import Fujii.BetaZeroMassArchimedean
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The Hadamard row for the primitive character of conductor four. Its index is the
project's open-strip zero subtype and its weight is the analytic order of the beta
function. The canonical product is unconditional. RH4 enters when taking real parts. -/
noncomputable section
open Complex
open GBLinnikMajorAnalyticCompletedZeros.Primitive GBLinnikMajorAnalyticCompletionOrder
open GBLinnikMajorAnalyticHadamardOrder GBLinnikMajorAnalyticCanonicalProduct
open GBLinnikMajorAnalyticGlobalRow Hadamard
namespace Fujii

abbrev betaCompletion := completion chi4

lemma betaCompletion_reflect (s : ℂ) : betaCompletion (1-s) = chi4.rootNumber * betaCompletion s := by
  have hi : chi4⁻¹ = chi4 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv
  have he := completion_fe chi4 ExplicitFormulaBridge.chi4_isPrimitive s
  rw [hi] at he
  exact he

lemma betaCompletion_nonzero_right {s : ℂ} (hs : 1 ≤ s.re) : betaCompletion s ≠ 0 := by
  intro h
  change completion chi4 s = 0 at h
  have he := uncomplete_apply chi4 (zero_lt_one.trans_le hs)
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) hs
    (by rw [he,h,zero_mul])

lemma betaCompletion_zero_iff (s : ℂ) : betaCompletion s = 0 ↔ ∃ ρ : StripZero, s = ρ.val := by
  constructor
  · intro hs
    have h₁ : s.re < 1 := lt_of_not_ge (fun h ↦ betaCompletion_nonzero_right h hs)
    have h₀ : 0 < s.re := by
      by_contra! hn
      have hr : 1 ≤ (1-s).re := by rw [sub_re, one_re]; linarith
      exact betaCompletion_nonzero_right hr (by rw [betaCompletion_reflect,hs,mul_zero])
    change completion chi4 s = 0 at hs
    exact ⟨⟨s,h₀,h₁,by rw [uncomplete_apply chi4 h₀,hs,zero_mul]⟩,rfl⟩
  · rintro ⟨ρ,rfl⟩
    have h := ρ.property.2.2
    rw [uncomplete_apply chi4 ρ.property.1] at h
    exact (mul_eq_zero.mp h).resolve_right (uncompletionFactor_nonzero chi4 ρ.property.1)

private def betaZeroFamily : ZeroSetMultiplicity betaCompletion where
  Zero := StripZero
  z := Subtype.val
  isZero z := (betaCompletion_zero_iff z.val).mpr ⟨z,rfl⟩
  mult := zeroMultiplicity
  mult_pos := zeroMultiplicity_pos

/-- Logarithmic derivative of the actual completion, over exactly `StripZero`. -/
theorem betaCompletion_canonicalLogDeriv : canonicalLogDeriv betaCompletion
    (fun z : StripZero ↦ z.val) zeroMultiplicity := by
  let Z := betaZeroFamily
  let _ : Countable Z.Zero := stripZeroCountable
  have hd := completion_differentiable chi4 chi4_ne_one
  have hf := completion_hasFiniteOrder chi4 chi4_ne_one ExplicitFormulaBridge.chi4_isPrimitive
  have ho := completion_order_le_one chi4 chi4_ne_one ExplicitFormulaBridge.chi4_isPrimitive
  have hz (s : ℂ) : betaCompletion s = 0 ↔ ∃ z : Z.Zero, s = Z.z z := betaCompletion_zero_iff s
  have hi : Function.Injective Z.z := fun x y h ↦ Subtype.ext h
  have hn (z : Z.Zero) : Z.z z ≠ 0 := fun e ↦ by
    have h : 0 < (Z.z z).re := z.property.1
    simp [e] at h
  have hm (z : Z.Zero) : analyticOrderNatAt betaCompletion (Z.z z) = Z.mult z :=
    completion_orderNatAt chi4 chi4_ne_one z.property.1
  have hs := Hadamard.General.summable_mult_div_norm_pow_of_order_le
    hd hf (by norm_num : (0:ℝ) ≤ 1) ho Z hz hi hn hm
  have hs' : Summable (fun z : StripZero ↦ (zeroMultiplicity z : ℝ)/‖z.val‖^2) := by
    norm_num at hs
    exact hs
  obtain ⟨g,hg,hF⟩ := Hadamard.General.hadamard_factorization_general _ hd hf
    (by norm_num : (0:ℝ) ≤ 1) ho Z hz hi hn hm
  obtain ⟨a,b,hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (by simpa using hg)
  apply canonical_from_product betaCompletion (fun z : StripZero ↦ z.val) zeroMultiplicity
    (fun s h z e ↦ h ((betaCompletion_zero_iff s).mpr ⟨z,e⟩)) hn hs' a b
  intro s
  have he := hF s
  norm_num only [Nat.floor_one] at he
  change betaCompletion s = exp (g.eval s) *
    ∏' j : (Σ i : StripZero, Fin (zeroMultiplicity i)), weierstrass_E 1 (s/j.1.val) at he
  simpa [hab] using he

private lemma betaCompletion_logDeriv_zero : logDeriv betaCompletion 0 = -logDeriv betaCompletion 1 := by
  have hd := completion_differentiable chi4 chi4_ne_one
  have hL := ((hd (1-(0:ℂ))).hasDerivAt.comp 0 ((hasDerivAt_id (0:ℂ)).const_sub 1))
  have hR := (hd 0).hasDerivAt.const_mul chi4.rootNumber
  have hL' : HasDerivAt (fun s : ℂ ↦ chi4.rootNumber * betaCompletion s)
      (-(deriv betaCompletion 1)) 0 := by
    simpa only [Function.comp_def, id_eq, sub_zero, neg_mul, mul_neg, mul_one, betaCompletion_reflect] using hL
  have hd' := hL'.unique hR
  have he := betaCompletion_reflect 0
  rw [sub_zero] at he
  have hε := DirichletCharacter.rootNumber_ne_zero ExplicitFormulaBridge.chi4_isPrimitive
  rw [logDeriv_apply, logDeriv_apply, ← neg_div, hd', he, mul_div_mul_left _ _ hε]

/-- The real Hadamard row at 1 and its reflected argument 0. -/
theorem betaZeroMass_hasSum_completed (hRH : RH4) : HasSum
    (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ) / (1/4 + ρ.val.im^2))
    (2 * (logDeriv betaCompletion 1).re) := by
  obtain ⟨b,hb⟩ := betaCompletion_canonicalLogDeriv
  have h₁ := betaCompletion_nonzero_right (s := 1) (by simp)
  have h₀ : betaCompletion 0 ≠ 0 := by
    intro h
    have he := betaCompletion_reflect 0
    simp [h] at he
    exact h₁ he
  obtain ⟨hs₁,he₁⟩ := hb 1 h₁
  obtain ⟨hs₀,he₀⟩ := hb 0 h₀
  have h := Complex.hasSum_re (hs₁.hasSum.sub hs₀.hasSum)
  have htotal : ((∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * term ρ.val 1) -
      ∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * term ρ.val 0).re =
      2 * (logDeriv betaCompletion 1).re := by
    have hA := congrArg Complex.re he₁
    have hB := congrArg Complex.re he₀
    rw [betaCompletion_logDeriv_zero, neg_re] at hB
    simp only [add_re] at hA hB
    rw [sub_re]
    linarith only [hA,hB]
  rw [htotal] at h
  apply h.congr_fun
  intro ρ
  change _ = ((zeroMultiplicity ρ : ℂ)*term ρ.val 1 - (zeroMultiplicity ρ : ℂ)*term ρ.val 0).re
  have he := term_difference (hRH ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2) 1 0
  norm_num [point, lorentz] at he
  rw [← mul_sub, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re, he]
  ring

/-- Paper's `B`, with conjugates both included and analytic multiplicities. -/
def betaZeroMass : ℝ := ∑' ρ : StripZero, (zeroMultiplicity ρ : ℝ) / (1/4 + ρ.val.im^2)

private lemma beta_odd_for_mass : chi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
  norm_num

/-- Equation (Section 2, lines 133–135) for the beta function of `RH4`. -/
theorem betaZeroMass_eq_logDeriv (hRH : RH4) : betaZeroMass =
    Real.log (4/Real.pi) - Real.eulerMascheroniConstant + 2 * (logDeriv chi4.LFunction 1).re := by
  have hc : chi4.completedLFunction 1 ≠ 0 := by
    intro h
    exact betaCompletion_nonzero_right (s := 1) (by simp) (by simp [betaCompletion,completion,h])
  have hΓ := GBLinnikWeilRightDecomp.gamma_nonzero chi4 (s := 1) (by norm_num)
  have hg := GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma hΓ
  rw [if_neg beta_odd_for_mass.not_even, show (1+1:ℂ)/2=1 by norm_num, Complex.digamma_one] at hg
  rw [betaZeroMass, (betaZeroMass_hasSum_completed hRH).tsum_eq,
    GBLinnikWeilRightDecomp.log_deriv_normalized_nonzero chi4 chi4_ne_one (by norm_num) hc,
    hg, Real.log_div (by norm_num) Real.pi_ne_zero]
  norm_num [Complex.log_re, Real.pi_pos.le]
  <;> ring

end Fujii
