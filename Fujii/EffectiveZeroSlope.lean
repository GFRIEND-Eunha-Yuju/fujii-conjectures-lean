import Fujii.EffectiveLineMass
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! An effective derivative estimate for the order-one symbol across the translated zeros.
Shift Gamma up once and bound its derivative directly by two real Euler integrals. -/
noncomputable section
open Set Complex MeasureTheory Filter
open scoped Topology
namespace Fujii.EffectiveMangoldt

private lemma unit_gamma {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
    (sub_nonneg.mpr hu) (sub_nonneg.mpr hl) (show (2-x)+(x-1)=1 by ring)
  simpa only [smul_eq_mul,Real.Gamma_one,Real.Gamma_two,mul_one,
    show 2-x+(x-1)*2=x by ring,show 2-x+(x-1)=1 by ring] using h

private lemma log_weight (t : ℝ) (ht : 0 < t) : |Real.log t| ≤ (3/8)*(t+t⁻¹) := by
  have he : 8/3 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h (x : ℝ) (hx : 0 < x) : Real.log x ≤ (3/8)*x := by
    have h₁ := Real.add_one_le_exp (Real.log x-1)
    rw [Real.exp_sub, Real.exp_log hx] at h₁
    have h₂ : x/Real.exp 1 ≤ (3/8)*x := (div_le_iff₀ (Real.exp_pos _)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right he hx.le])
    linarith only [h₁,h₂]
  have hi := h t⁻¹ (inv_pos.mpr ht)
  rw [Real.log_inv] at hi
  exact abs_le.mpr ⟨by linarith only [hi,ht],by linarith only [h t ht,inv_pos.mpr ht]⟩

private lemma gamma_deriv_euler_bound {w : ℂ} (hw : 1 < w.re) :
    ‖deriv Complex.Gamma w‖ ≤ (3/8) * (Real.Gamma (w.re+1) + Real.Gamma (w.re-1)) := by
  let F (p t : ℝ) := Real.exp (-t) * t^(p-1)
  have h₁ : IntegrableOn (F (w.re+1)) (Ioi 0) := Real.GammaIntegral_convergent (by linarith)
  have h₂ : IntegrableOn (F (w.re-1)) (Ioi 0) := Real.GammaIntegral_convergent (by linarith)
  rw [(Complex.hasDerivAt_Gamma_of_re_pos (zero_lt_one.trans hw)).deriv]
  apply (norm_integral_le_integral_norm _).trans
  calc _ ≤ ∫ t in Ioi (0:ℝ), (3/8:ℝ)*(F (w.re+1) t + F (w.re-1) t) := by
         apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ((h₁.add h₂).const_mul _)
         filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
         have ht' : 0 < t := ht
         simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
           Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.sub_re, Complex.one_re]
         calc t^(w.re-1) * (|Real.log t| * Real.exp (-t)) ≤
             t^(w.re-1)*(((3/8)*(t+t⁻¹))*Real.exp (-t)) := by gcongr; exact log_weight t ht'
              _ = _ := by
                have e₁ : t^(w.re-1)*t = t^(w.re+1-1) := by
                  rw [← Real.rpow_add_one ht'.ne']; congr 1; ring
                have e₂ : t^(w.re-1)*t⁻¹ = t^(w.re-1-1) := by rw [← Real.rpow_neg_one, ← Real.rpow_add ht']; ring_nf
                dsimp [F]; rw [← e₁, ← e₂]; ring
       _ = _ := by
         rw [integral_const_mul, integral_add h₁ h₂, Real.Gamma_eq_integral (by linarith : 0 < w.re+1),
           Real.Gamma_eq_integral (by linarith : 0 < w.re-1)]

private lemma gamma_masses {b : ℝ} (hl : -(3/20) ≤ b) (hu : b ≤ 1/20) :
    Real.Gamma (2+b+1) + Real.Gamma (2+b-1) ≤ 16/5 ∧
    (b ≤ 0 → Real.Gamma (2+b) ≤ 1) ∧ Real.Gamma (2+b) ≤ 21/20 := by
  have hp : 0 < 1+b := by linarith
  have he := Real.Gamma_add_one hp.ne'
  rw [show (1+b)+1=2+b by ring] at he
  rw [Real.Gamma_add_one (by linarith : 2+b ≠ 0),show 2+b-1=1+b by ring]
  by_cases hb : b ≤ 0
  · have h₂ := unit_gamma (x:=2+b) (by linarith) (by linarith)
    have h₁ : Real.Gamma (1+b) ≤ 20/17 := by
      have := mul_le_mul_of_nonneg_right (by linarith : 17/20 ≤ 1+b) (Real.Gamma_pos_of_pos hp).le
      linarith only [he,h₂,this]
    refine ⟨?_,fun _ ↦ h₂,by linarith⟩
    linarith only [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 2+b),hb,h₁]
  · have h₁ := unit_gamma (x:=1+b) (by linarith) (by linarith)
    have h₂ : Real.Gamma (2+b) ≤ 21/20 := by rw [he]; exact (mul_le_of_le_one_right hp.le h₁).trans (by linarith)
    refine ⟨?_,fun h ↦ (hb h).elim,h₂⟩
    linarith only [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 2+b),hu,h₁]

/-- Bound the logarithmic Euler integral one recurrence above the strip of interest. -/
theorem gamma_deriv_two_shift_le {z : ℂ} (hl : -(3/20) ≤ z.re) (hu : z.re ≤ 1/20) :
    ‖deriv Complex.Gamma (2+z)‖ ≤ 6/5 := by
  have he : (2+z).re = 2+z.re := by norm_num
  have hd := gamma_deriv_euler_bound (w:=2+z) (by rw [he]; linarith)
  rw [he] at hd
  linarith only [hd,(gamma_masses hl hu).1]

private lemma quotients {z : ℂ} (hl : -(3/20) ≤ z.re) :
    ‖z/(1+z)‖ ≤ 1 ∧ ‖(1+2*z)/(1+z)^2‖ ≤ 13/10 ∧
    (0 ≤ z.re → ‖(1+2*z)/(1+z)^2‖ ≤ 6/5) := by
  have hp : 0 < ‖1+z‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by simp; linarith))
  have h₁ : ‖1+z‖^2 = (1+z.re)^2 + z.im^2 := by simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have h₂ : ‖1+2*z‖^2 = 4*‖1+z‖^2-(3+4*z.re) := by rw [h₁]; simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have hz : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [norm_div, div_le_iff₀ hp,one_mul]
  constructor
  · nlinarith only [h₁,hz,hl,norm_nonneg z,hp]
  · simp only [norm_div, norm_pow, div_le_iff₀ (sq_pos_of_pos hp)]
    have h {k : ℝ} (hk : 0 < k) (hmin : 4 ≤ k^2*(3+4*z.re)) : ‖1+2*z‖ ≤ k*‖1+z‖^2 := by
      have : (k*‖1+z‖^2)^2 - ‖1+2*z‖^2 = (k*‖1+z‖^2-2/k)^2 + (3+4*z.re-4/k^2) := by
        rw [h₂]; field_simp; ring
      have hpos := (div_le_iff₀ (sq_pos_of_pos hk)).mpr (by linarith only [hmin] : 4 ≤ (3+4*z.re)*k^2)
      nlinarith only [this,hpos,sq_nonneg (k*‖1+z‖^2-2/k),norm_nonneg (1+2*z),mul_nonneg hk.le (sq_nonneg ‖1+z‖)]
    exact ⟨h (by norm_num) (by linarith),fun hp' ↦ h (by norm_num) (by linarith)⟩

private lemma ratio_identity (s b d v v' : ℂ) (hs : s ≠ 0) (hb : b ≠ 0) :
    s^2 * ((v'*d*(s*b)-v*(1*b+s*d))/(s*b)^2) = s*d/b*v' - (b+s*d)/b^2*v := by
  field_simp

set_option maxHeartbeats 850000 in
/-- Differentiability and the differentiated Gamma recurrence for the continued symbol. -/
theorem continuedSymbol_deriv_recurrence {a : ℝ} {s : ℂ} (hs : s ≠ 0)
    (hz : -1 < (s/(a:ℂ)).re) : DifferentiableAt ℂ (continuedSymbol a) s ∧
    s^2 * deriv (continuedSymbol a) s =
      let z := s/(a:ℂ)
      z/(1+z) * deriv Complex.Gamma (2+z) - (1+2*z)/(1+z)^2 * Complex.Gamma (2+z) := by
  let A : ℂ := a
  change -1 < (s/A).re at hz
  have hb : 1+s/A ≠ 0 := Complex.ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith only [hz])
  have hq := (hasDerivAt_id' s).div_const A
  have hg := (Complex.hasDerivAt_Gamma_of_re_pos (show 0 < (2+s/A).re by rw [show (2+s/A).re=2+(s/A).re by norm_num]; linarith only [hz])).differentiableAt.hasDerivAt
  have hd := (hg.comp s (hq.const_add 2)).div ((hasDerivAt_id' s).mul (hq.const_add 1)) (mul_ne_zero hs hb)
  have he : (continuedSymbol a) =ᶠ[𝓝 s] fun w : ℂ ↦ Complex.Gamma (2+w/A)/(w*(1+w/A)) := by
    filter_upwards [((continuousAt_const.add ((continuousAt_id (x:=s)).div_const A)).eventually_ne hb)] with w hw
    change 1+w/A ≠ 0 at hw
    change Complex.Gamma (1+w/A)/w = _
    rw [show 2+w/A=(1+w/A)+1 by ring,Complex.Gamma_add_one _ hw]
    by_cases hw' : w = 0
    · simp [hw']
    · field_simp
  have hm := hd.congr_of_eventuallyEq he
  refine ⟨hm.differentiableAt, ?_⟩
  rw [hm.deriv]
  let v := Complex.Gamma (2+s/A)
  let vd := deriv Complex.Gamma (2+s/A)
  change s^2 * ((vd*(1/A)*(s*(1+s/A))-v*(1*(1+s/A)+s*(1/A)))/(s*(1+s/A))^2) =
    s/A/(1+s/A)*vd - (1+2*(s/A))/(1+s/A)^2*v
  rw [ratio_identity _ _ _ _ _ hs hb,show s*(1/A)=s/A by ring,show 1+s/A+s/A=1+2*(s/A) by ring]

/-- On the strip crossed by the nontrivial zeros the scaled derivative has norm at most `5/2`. -/
theorem continuedSymbol_scaled_deriv_le {a : ℝ} {s : ℂ} (hs : s ≠ 0)
    (hl : -(3/20) ≤ (s/(a:ℂ)).re) (hu : (s/(a:ℂ)).re ≤ 1/20) :
    ‖s^2 * deriv (continuedSymbol a) s‖ ≤ 5/2 := by
  let z := s/(a:ℂ)
  rw [(continuedSymbol_deriv_recurrence hs (by linarith)).2]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul]
  have hq := quotients hl
  change -(3/20) ≤ z.re at hl
  have hG := norm_Gamma_le_real (z:=2+z) (by rw [show (2+z).re=2+z.re by norm_num]; linarith only [hl])
  rw [show (2+z).re = 2+z.re by norm_num] at hG
  have hd := mul_le_mul hq.1 (gamma_deriv_two_shift_le hl hu) (norm_nonneg _) (by norm_num)
  have hm := gamma_masses hl hu
  by_cases hb : z.re ≤ 0
  · have h := mul_le_mul hq.2.1 (hG.trans (hm.2.1 hb)) (norm_nonneg _) (by norm_num)
    linarith only [hd,h]
  · have h := mul_le_mul (hq.2.2 (le_of_not_ge hb)) (hG.trans hm.2.2) (norm_nonneg _) (by norm_num)
    linarith only [hd,h]

end Fujii.EffectiveMangoldt
