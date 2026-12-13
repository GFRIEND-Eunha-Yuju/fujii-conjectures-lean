import Fujii.SpectralContinuity

/-! Joint continuity in sharpness, order and scale for the prime sum of §3. -/
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Fujii

/-- Mellin inversion is jointly continuous on positive triples. The integrable majorant
uses one fixed contour on a neighbourhood of the three parameters. -/
theorem tendsto_inverseKernel_params {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A R T : ι → ℝ} {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (hA : Tendsto A l (𝓝 a)) (hR : Tendsto R l (𝓝 r)) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i ↦ inverseKernel (A i) (R i) (T i)) l (𝓝 (inverseKernel a r t)) := by
  let F (a r t u : ℝ) := inverseIntegrand a r t (vertical 1 u)
  have he (a r t : ℝ) : inverseKernel a r t = (1 / (2 * Real.pi)) • ∫ u, F a r t u := by
    simp only [F, inverseKernel, mellinInv, inverseIntegrand, vertical, smul_eq_mul]
  obtain ⟨C,hC,h⟩ := mellinSymbol_polyBound_box (a₁ := a+1) (r₁ := r+1) (b := 1)
    (half_pos ha) (half_pos hr) one_pos 2
  let g (u : ℝ) := ((t/2)⁻¹ * C) * (1+‖u‖)^(-(2:ℝ))
  have hg : Integrable g := (integrable_one_add_norm (E := ℝ)
    (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul _
  have hb : ∀ᶠ i in l, A i ∈ Icc (a/2) (a+1) ∧ R i ∈ Icc (r/2) (r+1) ∧ t/2 < T i := by
    filter_upwards [hA.eventually_const_lt (show a/2 < a by linarith), hA.eventually_lt_const (show a < a+1 by linarith),
      hR.eventually_const_lt (show r/2 < r by linarith), hR.eventually_lt_const (show r < r+1 by linarith),
      hT.eventually_const_lt (show t/2 < t by linarith)] with i h1 h2 h3 h4 h5
    exact ⟨⟨h1.le,h2.le⟩,⟨h3.le,h4.le⟩,h5⟩
  simp_rw [he]
  apply Filter.Tendsto.const_smul
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · filter_upwards [hb] with i hi
    exact (inverseIntegrand_verticalIntegrable ((half_pos ha).trans_le hi.1.1)
      ((half_pos hr).trans_le hi.2.1.1) ((half_pos ht).trans hi.2.2) one_pos).aestronglyMeasurable
  · filter_upwards [hb] with i hi
    apply Eventually.of_forall
    intro u
    have hiT := (half_pos ht).trans hi.2.2
    have hM := h _ hi.1 _ hi.2.1 1 ⟨le_rfl,le_rfl⟩ u
    dsimp only [F]; rw [inverseIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hiT, neg_re, vertical_re, Real.rpow_neg_one]
    calc _ ≤ (t/2)⁻¹ * (C / (1+|u|)^2) := mul_le_mul (inv_anti₀ (half_pos ht) hi.2.2.le) hM (norm_nonneg _) (by positivity)
         _ = g u := by simp only [g, Real.norm_eq_abs, Real.rpow_neg (show 0 ≤ 1+|u| by positivity), Real.rpow_two, div_eq_mul_inv]; ring
  · apply Eventually.of_forall
    intro u
    have hpow := ((Complex.continuous_ofReal.tendsto t).comp hT).cpow
      (tendsto_const_nhds (x := -(vertical 1 u))) (Complex.ofReal_mem_slitPlane.mpr ht)
    have hsym := (continuousAt_mellinSymbol_params (p := (a,r)) ha (s := vertical 1 u) (by simp)).tendsto.comp (hA.prodMk_nhds hR)
    exact hpow.mul hsym

/-- Joint continuity of the actual prime sum. A second contour, at real part two,
gives a summable majorant for the tail over the positive integers. -/
theorem tendsto_fractionalRace_params {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A R Y : ι → ℝ} {a r X : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : 0 < X)
    (hA : Tendsto A l (𝓝 a)) (hR : Tendsto R l (𝓝 r)) (hY : Tendsto Y l (𝓝 X)) :
    Tendsto (fun i ↦ fractionalRace (A i) (R i) (Y i)) l (𝓝 (fractionalRace a r X)) := by
  obtain ⟨B,hB,h⟩ := lineMass_uniform_box (a₁ := a+1) (r₁ := r+1) (d := 2) (half_pos ha) (half_pos hr) (by norm_num)
  let term (a r X : ℝ) (n : ℕ) := primeCoeff n * (inverseKernel a r (n/X)).re
  let D := B * (X+1)^2
  apply tendsto_tsum_of_dominated_convergence (f := fun i ↦ term (A i) (R i) (Y i)) (g := term a r X)
    ((Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ) < -1)).mul_left D)
  · intro n
    by_cases hn : n = 0
    · subst n; simpa [term, primeCoeff] using (tendsto_const_nhds (f := l) (x := (0:ℝ)))
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (Complex.continuous_re.tendsto _ |>.comp (tendsto_inverseKernel_params ha hr (div_pos hp hX) hA hR
      (tendsto_const_nhds.div hY hX.ne'))).const_mul _
  · filter_upwards [hA.eventually_const_lt (show a/2 < a by linarith), hA.eventually_lt_const (show a < a+1 by linarith),
      hR.eventually_const_lt (show r/2 < r by linarith), hR.eventually_lt_const (show r < r+1 by linarith),
      hY.eventually_const_lt hX, hY.eventually_lt_const (show X < X+1 by linarith)] with i ha0 ha1 hr0 hr1 hY0 hY1 n
    by_cases hn : n = 0
    · subst n; simp [term,primeCoeff]
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hM := norm_inverseKernel_le (σ := 2) ((half_pos ha).trans ha0) ((half_pos hr).trans hr0) (div_pos hp hY0) (by norm_num)
    have he : ((n:ℝ)/(Y i)) ^ (-(2:ℝ)) = (Y i)^2 * (n:ℝ)^(-(2:ℝ)) := by
      rw [Real.div_rpow hp.le hY0.le, Real.rpow_neg hY0.le, Real.rpow_two, div_inv_eq_mul]; ring
    calc ‖term (A i) (R i) (Y i) n‖ ≤ 1 * ‖inverseKernel (A i) (R i) (n/Y i)‖ := by
           dsimp only [term]; rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul (abs_primeCoeff_le n) (abs_re_le_norm _) (abs_nonneg _) zero_le_one
         _ ≤ lineMass (A i) (R i) 2 * ((n:ℝ)/(Y i))^(-(2:ℝ)) := by simpa using hM
         _ ≤ B * ((n:ℝ)/(Y i))^(-(2:ℝ)) := mul_le_mul_of_nonneg_right (h _ ⟨ha0.le,ha1.le⟩ _ ⟨hr0.le,hr1.le⟩) (by positivity)
         _ ≤ D * (n:ℝ)^(-(2:ℝ)) := by rw [he]; dsimp [D]; rw [← mul_assoc]; gcongr

/-- The witness at any fixed scale varies continuously in the order. -/
theorem continuousAt_fractionalRace_order {a r X : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : 0 < X) :
    ContinuousAt (fun q ↦ fractionalRace a q X) r :=
  tendsto_fractionalRace_params ha hr hX tendsto_const_nhds tendsto_id tendsto_const_nhds

end Fujii
