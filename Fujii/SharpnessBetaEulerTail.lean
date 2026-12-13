import Fujii.SharpnessBetaEulerDifference
import Fujii.BetaZeroMassTail

/-! Abel integrals for the Euler-transformed tail of the mod-four beta series. -/
noncomputable section
open Set MeasureTheory Fujii.BetaMassCalc
open LeanLab.PNTPort.DirichletZF (LFunction_eq_integral)
namespace Fujii.SharpnessBetaEuler

/-- The `j`th normalized difference of the alternating tail starting at `1+d`. -/
def tail (j : ℕ) (s : ℂ) (d : ℝ) : ℂ :=
  s * ∫ t in Ioi (1:ℝ), (tile t : ℂ) * powerDiff j (s+1) (t+d)

private theorem shift_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (d : ℝ) : (∫ t in Ioi (1:ℝ), g (t+d)) = ∫ t in Ioi (1+d), g t := by
  have h : (fun t : ℝ ↦ t+d) ⁻¹' Ioi (1+d) = Ioi 1 := by ext t; simp
  rw [← h]
  exact (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (Homeomorph.addRight d).measurableEmbedding g (Ioi (1+d))

private theorem tile_norm_le_one (t : ℝ) : ‖(tile t : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tile_mem _).1] using (tile_mem t).2

private theorem kernel_integrable (j : ℕ) {s : ℂ} (hs : 0 < s.re) {d : ℝ} (hd : 0 ≤ d) :
    IntegrableOn (fun t ↦ powerDiff j (s+1) (t+d)) (Ioi (1:ℝ)) := by
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hq : 0 < (s+1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hk : -(s+1).re - (j:ℝ) < -1 := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hc : ContinuousOn (fun t ↦ powerDiff j (s+1) (t+d)) (Ioi (1:ℝ)) := by
    intro t ht
    exact ((hasDerivAt_powerDiff j hq (by linarith [mem_Ioi.mp ht] : 0 < t+d)).comp_add_const t d).continuousAt.continuousWithinAt
  apply ((integrableOn_add_rpow_Ioi_of_lt hk (by linarith : -d < 1)).const_mul ((‖s+1‖ + j)^j)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
  exact norm_powerDiff_le j hq le_rfl (by linarith [mem_Ioi.mp ht])

/-- The defining tail integral converges absolutely throughout the open right half-plane. -/
theorem integrable_tile_powerDiff (j : ℕ) {s : ℂ} (hs : 0 < s.re) {d : ℝ} (hd : 0 ≤ d) :
    IntegrableOn (fun t ↦ (tile t : ℂ) * powerDiff j (s+1) (t+d)) (Ioi (1:ℝ)) := by
  have hk := kernel_integrable j hs hd
  apply hk.norm.mono' ((Complex.continuous_ofReal.measurable.comp measurable_tile).aestronglyMeasurable.mul hk.aestronglyMeasurable)
  filter_upwards with t
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (tile_norm_le_one t))

/-- The unshifted undifferenced Abel integral is the actual mod-four L-function. -/
theorem beta_eq_tail {s : ℂ} (hs : 0 < s.re) : chi4.LFunction s = tail 0 s 0 := by
  rw [LFunction_eq_integral chi4_ne_one hs, tail]
  simp only [tile_cast, powerDiff, add_zero]

private theorem tail_zero_add_shift {s : ℂ} (hs : 0 < s.re) {d : ℝ} (hd : 0 ≤ d) :
    tail 0 s d + tail 0 s (d+2) = powerDiff 0 s (1+d) := by
  let f := fun t : ℝ ↦ powerDiff 0 (s+1) (t+d)
  let occ := fun t : ℝ ↦ (tile t : ℂ) * f t
  let gap := fun t : ℝ ↦ f t - occ t
  have hf : IntegrableOn f (Ioi (1:ℝ)) := kernel_integrable 0 hs hd
  have ho : IntegrableOn occ (Ioi (1:ℝ)) := integrable_tile_powerDiff 0 hs hd
  have hg : IntegrableOn gap (Ioi (1:ℝ)) := hf.sub ho
  have hgap : (∫ t in Ioi (1:ℝ), gap t) = ∫ t in Ioi (1+2), gap t := by
    apply sub_eq_zero.mp
    rw [intervalIntegral.integral_Ioi_sub_Ioi hg (by norm_num),
      intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 1+2), integral_Ioc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hb := tile_bin (n:=1) (by decide) (t:=t) (by simpa using ht)
    simp [gap, occ, hb]
  have hnext : (∫ t in Ioi (1:ℝ), (tile t : ℂ) * powerDiff 0 (s+1) (t+(d+2))) =
      ∫ t in Ioi (1:ℝ), gap t := by
    rw [hgap, ← shift_integral gap 2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [gap, occ, f, tile_shift (by linarith [mem_Ioi.mp ht] : 0 ≤ t), Complex.ofReal_sub,
      Complex.ofReal_one, show t+(d+2) = (t+2)+d by ring]
    ring
  have hn : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hp : (-(s+1)).re < -1 := by simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
  change s * (∫ t in Ioi (1:ℝ), occ t) + s * (∫ t in Ioi (1:ℝ), _) = _
  rw [hnext, ← mul_add]
  change s * ((∫ t in Ioi (1:ℝ), occ t) + (∫ t in Ioi (1:ℝ), f t - occ t)) = _
  rw [integral_sub hf ho, add_sub_cancel]
  change s * (∫ t in Ioi (1:ℝ), ((t+d : ℝ):ℂ)^(-(s+1))) = _
  rw [shift_integral (fun x : ℝ ↦ (x:ℂ)^(-(s+1))) d, integral_Ioi_cpow_of_lt hp (by linarith)]
  simp only [show -(s+1)+1 = -s by ring, powerDiff]
  field_simp

/-- Raising the Euler order takes a normalized difference in the starting offset. -/
theorem tail_succ (j : ℕ) {s : ℂ} (hs : 0 < s.re) {d : ℝ} (hd : 0 ≤ d) :
    tail (j+1) s d = (tail j s d - tail j s (d+2)) / 2 := by
  let f := fun t : ℝ ↦ (tile t : ℂ) * powerDiff j (s+1) (t+d)
  let g := fun t : ℝ ↦ (tile t : ℂ) * powerDiff j (s+1) (t+(d+2))
  have he (t : ℝ) : (tile t : ℂ) * powerDiff (j+1) (s+1) (t+d) = (f t - g t) * (2:ℂ)⁻¹ := by
    simp only [f, g, powerDiff, add_assoc]; ring
  unfold tail
  simp_rw [he]
  rw [integral_mul_const, integral_sub (integrable_tile_powerDiff j hs hd) (integrable_tile_powerDiff j hs (by linarith : 0 ≤ d+2))]
  ring

/-- Successive tail offsets add to the first normalized power difference. -/
theorem tail_add_shift (j : ℕ) {s : ℂ} (hs : 0 < s.re) {d : ℝ} (hd : 0 ≤ d) :
    tail j s d + tail j s (d+2) = powerDiff j s (1+d) := by
  induction j generalizing d with
  | zero => exact tail_zero_add_shift hs hd
  | succ j ih =>
    rw [tail_succ j hs hd, tail_succ j hs (by linarith : 0 ≤ d+2), powerDiff,
      ← ih hd, show (1+d)+2 = 1+(d+2) by ring, ← ih (by linarith : 0 ≤ d+2)]
    ring

/-- One Euler step extracts half the next normalized power difference. -/
theorem tail_eq_half_add_succ (j : ℕ) {s : ℂ} (hs : 0 < s.re) {d : ℝ} (hd : 0 ≤ d) :
    tail j s d = powerDiff j s (1+d) / 2 + tail (j+1) s d := by
  rw [tail_succ j hs hd, ← tail_add_shift j hs hd]; ring

/-- Explicit decay in the Euler order after the offset `d`. -/
theorem norm_tail_le (j : ℕ) {s : ℂ} (hs : 0 < s.re) {d B : ℝ} (hd : 0 ≤ d)
    (hB : ‖s+1‖ + j ≤ B) :
    ‖tail j s d‖ ≤ ‖s‖ / (s.re + j) * (1+d)^(-s.re) * (B/(1+d))^j := by
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hq : 0 < (s+1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hk : -(s+1).re - (j:ℝ) < -1 := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hx : 0 < 1+d := by linarith
  have hden : 0 < s.re+j := by linarith
  have hint := (integrableOn_add_rpow_Ioi_of_lt hk (by linarith : -d < 1)).const_mul (B^j)
  have hmaj : ‖∫ t in Ioi (1:ℝ), (tile t : ℂ) * powerDiff j (s+1) (t+d)‖ ≤
      ∫ t in Ioi (1:ℝ), B^j * (t+d)^(-(s+1).re-j) := by
    apply norm_integral_le_of_norm_le hint
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (tile_norm_le_one t)).trans
      (norm_powerDiff_le j hq hB (by linarith [mem_Ioi.mp ht])))
  rw [integral_const_mul, shift_integral (fun t : ℝ ↦ t^(-(s+1).re-j)) d,
      integral_Ioi_rpow_of_lt hk hx] at hmaj
  rw [tail, norm_mul]
  refine (mul_le_mul_of_nonneg_left hmaj (norm_nonneg _)).trans_eq ?_
  simp only [Complex.add_re, Complex.one_re]
  rw [show -(s.re+1)-(j:ℝ)+1 = -(s.re+(j:ℝ)) by ring,
    Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_natCast, div_pow, Real.rpow_neg hx.le, neg_div_neg_eq]
  ring

end Fujii.SharpnessBetaEuler
