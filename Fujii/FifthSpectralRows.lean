import Fujii.FifthSpectralRational
import Fujii.BetaZeroMassIdentity

/-! Real evaluation of the Hadamard rows for the completed Dirichlet beta function.
Subtracting the row at one cancels the affine factor of the canonical product. -/
noncomputable section
open Complex GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticCompletedZeros.Primitive
namespace Fujii

private lemma fifth_inv_re {z : ℂ} (hz : z.re = 1/2) (s : ℝ) :
    ((s : ℂ) - z)⁻¹.re = fifthRow (s-1/2) z.im := by
  simp only [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, hz, zero_sub, neg_mul_neg, fifthRow, sq]

/-- The series runs over both signs of the ordinate, with analytic multiplicity. -/
theorem fifthRow_hasSum (hRH : RH4) {s : ℝ} (hs : 1 ≤ s) :
    HasSum (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ) * fifthRow (s-1/2) ρ.val.im)
      (logDeriv betaCompletion (s : ℂ)).re := by
  obtain ⟨b,hb⟩ := betaCompletion_canonicalLogDeriv
  obtain ⟨hs₁,he₁⟩ := hb 1 (betaCompletion_nonzero_right (by simp))
  obtain ⟨hs₂,he₂⟩ := hb (s : ℂ) (betaCompletion_nonzero_right hs)
  have hd := Complex.hasSum_re (hs₂.hasSum.sub hs₁.hasSum)
  have h := hd.add ((betaZeroMass_hasSum_completed hRH).mul_left (1/2 : ℝ))
  have he : ((∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ)*term ρ.val (s : ℂ)) -
      ∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ)*term ρ.val 1).re +
      (1/2:ℝ) * (2 * (logDeriv betaCompletion 1).re) = (logDeriv betaCompletion (s : ℂ)).re := by
    rw [he₁,he₂,Complex.add_re,Complex.add_re,Complex.sub_re]; ring
  rw [he] at h
  apply h.congr_fun
  intro ρ
  have hz := hRH ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2
  change _ = ((zeroMultiplicity ρ : ℂ)*term ρ.val (s : ℂ) -
    (zeroMultiplicity ρ : ℂ)*term ρ.val 1).re + (1/2:ℝ)*(_ / (1/4 + ρ.val.im^2))
  rw [← mul_sub, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, term, term,
    add_sub_add_right_eq_sub, Complex.sub_re, fifth_inv_re hz s,
    show (1:ℂ) = ((1:ℝ):ℂ) from rfl, fifth_inv_re hz 1]
  norm_num [fifthRow]
  ring

/-- At odd positive integers the Gamma term is a rational harmonic number plus the
same real archimedean constant in every row. -/
theorem fifth_completed_odd_re (k : ℕ) :
    (logDeriv betaCompletion (2*(k : ℂ)+1)).re =
      (Real.log (4/Real.pi) - Real.eulerMascheroniConstant + harmonic k)/2 +
      (logDeriv chi4.LFunction (2*(k : ℂ)+1)).re := by
  let z : ℂ := 2*k+1
  have h₁ : 1 ≤ z.re := by simp [z]
  have hz := zero_lt_one.trans_le h₁
  have hc : chi4.completedLFunction z ≠ 0 := fun e ↦
    betaCompletion_nonzero_right h₁ (by simp [betaCompletion,completion,e])
  have hodd : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 by decide]; norm_num
  have hΓ := GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma
    (GBLinnikWeilRightDecomp.gamma_nonzero chi4 hz)
  rw [ite_eq_right hodd.not_even, show (z+1)/2 = (k : ℂ)+1 by dsimp [z]; ring,
    Complex.digamma_nat_add_one] at hΓ
  change (logDeriv betaCompletion z).re = _ + (logDeriv chi4.LFunction z).re
  rw [GBLinnikWeilRightDecomp.log_deriv_normalized_nonzero chi4 chi4_ne_one hz hc,
    hΓ, Real.log_div (by norm_num) Real.pi_ne_zero]
  norm_num [Complex.log_re, Real.pi_pos.le]
  ring

end Fujii
