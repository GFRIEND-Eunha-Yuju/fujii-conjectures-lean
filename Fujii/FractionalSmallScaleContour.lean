import Fujii.FractionalSmallScaleSaddle
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Choose a real Mellin line by its digamma drift. Its mass bounds the kernel at
all positive arguments, and the centered integral gives its value at the saddle. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace Fujii.SmallScaleSaddle

private def psi (c : ℝ) : ℝ := (Complex.digamma c).re

private lemma drift_one (r c : ℝ) : levyDrift 1 r c = r * psi c := by
  simp [levyDrift, psi]

private lemma psi_continuousAt {c : ℝ} (hc : 0 < c) : ContinuousAt psi c := by
  have hd : ContinuousAt Complex.digamma (c : ℂ) := by
    apply (analyticOnNhd_logGamma (c : ℂ) hc).deriv.continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_rightHalfPlane.mem_nhds (show (c : ℂ) ∈ rightHalfPlane from hc)] with z hz
    exact (hasDerivAt_logGamma_digamma hz).deriv.symm
  exact Complex.continuous_re.continuousAt.comp (hd.comp Complex.continuous_ofReal.continuousAt)

private theorem exists_line {C y r : ℝ} (hC : 0 < C) (hr : 0 < r) (hy : r * psi C ≤ y) :
    ∃ c ≥ C, levyDrift 1 r c = y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max C (Real.exp (y/r + Real.eulerMascheroniConstant)))
  let d : ℝ := (n : ℝ) + 1
  have hnC : C < (n : ℝ) := (le_max_left ..).trans_lt hn
  have hnE : Real.exp (y/r + Real.eulerMascheroniConstant) < (n : ℝ) := (le_max_right ..).trans_lt hn
  have hCd : C ≤ d := by dsimp [d]; linarith only [hnC]
  have hlog : y/r + Real.eulerMascheroniConstant ≤ Real.log d := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (show 0 < d by dsimp [d]; positivity)]
    dsimp only [d]; linarith only [hnE]
  have hpsi : psi d = (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
    simp [psi, d, Complex.digamma_nat_add_one]
  have hd : y ≤ r * psi d := by
    rw [hpsi, mul_comm, ← div_le_iff₀ hr]
    have hh : Real.log d ≤ harmonic n := by simpa [d] using log_add_one_le_harmonic n
    linarith only [hh, hlog]
  have hcont : ContinuousOn (fun c => r * psi c) (Icc C d) := fun c hc =>
    (continuousAt_const.mul (psi_continuousAt (hC.trans_le hc.1))).continuousWithinAt
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc hCd hcont (show y ∈ Icc (r*psi C) (r*psi d) from ⟨hy,hd⟩)
  exact ⟨c, hc.1, (drift_one r c).trans he⟩

/-- Above any prescribed line, the drift can be matched to the argument `3/X`,
with the small-scale cutoff uniform for `a ≥ a₀` and `0 < r ≤ R`. -/
theorem exists_saddle_uniform {a₀ R C : ℝ} (ha₀ : 0 < a₀) (hR : 0 < R) (hC : 0 < C) :
    ∃ δ > 0, ∀ a ≥ a₀, ∀ r > 0, r ≤ R → ∀ X > 0, X < δ →
      ∃ c ≥ C, Real.log ((3/X)^a) = levyDrift 1 r c := by
  let b := R * max 0 (psi C) / a₀
  refine ⟨3 / Real.exp b, by positivity, ?_⟩
  intro a ha r hr hrR X hX hsmall
  have hx : 0 < 3/X := by positivity
  have hb : b < Real.log (3/X) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log hx, lt_div_iff₀ hX, mul_comm]
    exact (lt_div_iff₀ (Real.exp_pos b)).mp hsmall
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg hR.le (le_max_left ..)) ha₀.le
  have hleft : r*psi C ≤ Real.log ((3/X)^a) := by
    rw [Real.log_rpow hx]
    calc r * psi C ≤ R * max 0 (psi C) := (mul_le_mul_of_nonneg_left (le_max_right ..) hr.le).trans
           (mul_le_mul_of_nonneg_right hrR (le_max_left ..))
         _ = a₀ * b := by dsimp [b]; field_simp
         _ ≤ a * Real.log (3/X) := mul_le_mul ha hb.le hb0 (ha₀.le.trans ha)
  obtain ⟨c, hc, he⟩ := exists_line hC hr hleft
  exact ⟨c, hc, he.symm⟩

private lemma integral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {s : ℝ} (hs : 0 < s) : (∫ t, f t) = s • ∫ u, f (s*u) := by
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

private lemma symbol_factors {c : ℝ} (hc : 0 < c) (r t : ℝ) :
    mellinSymbol 1 r (vertical c t) =
      Complex.exp ((t:ℂ) * I * (levyDrift 1 r c : ℂ)) * Complex.exp ((r:ℂ) * centered c t) *
        ((Real.Gamma c ^ r : ℝ) : ℂ) := by
  have h := (div_eq_iff (show mellinSymbol 1 r (c : ℂ) ≠ 0 from Complex.exp_ne_zero _)).mp
    (mellinSymbol_ratio_eq_levyExp one_pos hc r t)
  simpa only [vertical, centered, Complex.exp_add, mellinSymbol_real one_pos hc r, div_one] using h

private lemma power_factors {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    (x:ℂ) ^ (-vertical c t) = ((x^(-c) : ℝ) : ℂ) * Complex.exp (-((t:ℂ)*I*(Real.log x : ℂ))) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
    Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; simp only [vertical, Complex.ofReal_mul, Complex.ofReal_neg]; ring

private def massFactor (r s : ℝ) : ℝ := 1 / (2 * Real.pi) * s * Real.Gamma (s^2) ^ r

private lemma massFactor_pos {s : ℝ} (hs : 0 < s) (r : ℝ) : 0 < massFactor r s :=
  mul_pos (mul_pos (by positivity) hs) (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (sq_pos_of_pos hs)) r)

private lemma lineMass_scaled {s : ℝ} (hs : 0 < s) (r : ℝ) :
    lineMass 1 r (s^2) = massFactor r s * ∫ u, ‖wave r s u‖ := by
  let f (t : ℝ) := ‖mellinSymbol 1 r (vertical (s^2) t)‖
  have hc := sq_pos_of_pos hs
  have hg := Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hc) r
  have hF (u : ℝ) : f (s*u) = Real.Gamma (s^2)^r * ‖wave r s u‖ := by
    dsimp only [f]
    rw [symbol_factors hc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg,
      Complex.norm_exp]
    simp [wave, mul_comm]
  change 1 / (2*Real.pi) * (∫ t, f t) = _
  rw [integral_scale f hs]; simp_rw [hF]; rw [integral_const_mul, smul_eq_mul]; unfold massFactor; ring

private lemma cancel_phase (A G q w : ℂ) :
    A * Complex.exp (-q) * (Complex.exp q * w * G) = (A * G) * w := by
  calc _ = (A * G) * (Complex.exp (-q) * Complex.exp q) * w := by ring
       _ = _ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma at_saddle {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 < x)
    (he : Real.log x = levyDrift 1 r (s^2)) :
    inverseKernel 1 r x = (massFactor r s * x^(-(s^2))) • ∫ u, wave r s u := by
  let f (t : ℝ) := inverseIntegrand 1 r x (vertical (s^2) t)
  have hc := sq_pos_of_pos hs
  have hF (u : ℝ) : f (s*u) = (x^(-(s^2)) * Real.Gamma (s^2)^r : ℝ) • wave r s u := by
    dsimp only [f]
    rw [inverseIntegrand, power_factors hx, symbol_factors hc, ← he, Complex.real_smul]
    simp only [Complex.ofReal_mul, wave]
    exact cancel_phase _ _ _ _
  rw [inverseKernel_eq_line one_pos hr hx hc]
  change (1 / (2 * Real.pi) : ℝ) • (∫ t, f t) = _
  rw [integral_scale f hs]; simp_rw [hF]; rw [integral_smul]; simp only [smul_smul]
  congr 1; unfold massFactor; ring

/-- Compare every positive argument to the saddle value on the same Mellin line. -/
theorem kernel_comparison {a r s x L U : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hx : 0 < x)
    (he : Real.log (x^a) = levyDrift 1 r (s^2)) (hL : 0 < L) (hU : 0 < U)
    (hl : L ≤ (∫ u, wave r s u).re) (hu : (∫ u, ‖wave r s u‖) ≤ U) :
    0 < (inverseKernel a r x).re ∧ ∀ t > 0,
      ‖inverseKernel a r t‖ ≤ U/L * (x/t)^(a*s^2) * (inverseKernel a r x).re := by
  let A := a^(1-r) * massFactor r s
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos ha _) (massFactor_pos hs r)
  have hxa := Real.rpow_pos_of_pos hx a
  have hpow := Real.rpow_pos_of_pos hxa (-(s^2))
  have hval : (inverseKernel a r x).re = A * (x^a)^(-(s^2)) * (∫ u, wave r s u).re := by
    rw [inverseKernel_eq_one_rpow ha hr hx, at_saddle hr hs hxa he, smul_smul, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only [A]; ring
  have hlow : A * (x^a)^(-(s^2)) * L ≤ (inverseKernel a r x).re := by
    rw [hval]; exact mul_le_mul_of_nonneg_left hl (mul_pos hA hpow).le
  refine ⟨(mul_pos (mul_pos hA hpow) hL).trans_le hlow, ?_⟩
  intro t ht
  have hta := Real.rpow_pos_of_pos ht a
  have hcancel : (x/t)^(a*s^2) * (x^a)^(-(s^2)) = (t^a)^(-(s^2)) := by
    rw [Real.div_rpow hx.le ht.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul ht.le, mul_neg,
      Real.rpow_neg hx.le, Real.rpow_neg ht.le]
    field_simp [(Real.rpow_pos_of_pos hx (a*s^2)).ne']
  calc
    ‖inverseKernel a r t‖ ≤ a^(1-r) * (lineMass 1 r (s^2) * (t^a)^(-(s^2))) := by
      rw [inverseKernel_eq_one_rpow ha hr ht, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ha _)]
      exact mul_le_mul_of_nonneg_left (norm_inverseKernel_le one_pos hr hta (sq_pos_of_pos hs)) (Real.rpow_nonneg ha.le _)
    _ ≤ A * U * (t^a)^(-(s^2)) := by
      rw [lineMass_scaled hs]; dsimp only [A]
      have hmul := mul_le_mul_of_nonneg_left hu (massFactor_pos hs r).le
      calc _ ≤ a^(1-r) * ((massFactor r s * U) * (t^a)^(-(s^2))) := by gcongr
           _ = _ := by ring
    _ = U/L * (x/t)^(a*s^2) * (A * (x^a)^(-(s^2)) * L) := by rw [← hcancel]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (mul_nonneg (div_nonneg hU.le hL.le) (Real.rpow_nonneg (div_nonneg hx.le ht.le) _))

end Fujii.SmallScaleSaddle
