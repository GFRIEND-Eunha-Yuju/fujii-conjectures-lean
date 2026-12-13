import Fujii.FractionalLaplaceMoments

/-! Pointwise sign detection by gamma kernels centered at an arbitrary positive point.
Their variance is `c²/(j+1)`. A bounded continuous negative value admits a quadratic
upper bound with negative constant term, so some weighted moment is strictly negative. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace Fujii

private def gammaProbe (j : ℕ) (d t : ℝ) := Real.exp (-(d*t)) * t^j
private def probeMass (j : ℕ) (d : ℝ) := (1/d)^(j+1) * j.factorial

private lemma gammaProbe_integrable (j : ℕ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (gammaProbe j d) (Ioi 0) := by
  change IntegrableOn (fun t : ℝ => Real.exp (-(d*t)) * t^j) (Ioi 0)
  simpa only [Real.rpow_natCast] using
    (integrableOn_fractionalLaplace_weight hd ((neg_lt_zero.mpr one_pos).trans_le (Nat.cast_nonneg j)))

private lemma gammaProbe_integral (j : ℕ) {d : ℝ} (hd : 0 < d) :
    (∫ t in Ioi (0:ℝ), gammaProbe j d t) = probeMass j d := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (j:ℝ)+1 by positivity) hd
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_succ, Real.rpow_natCast] at h
  simpa only [gammaProbe, probeMass, mul_comm] using h

private lemma probeMass_succ (j : ℕ) (d : ℝ) :
    probeMass (j+1) d = ((j:ℝ)+1)/d * probeMass j d := by
  simp only [probeMass, pow_succ (1/d) (j+1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

private lemma gammaProbe_quadratic {c : ℝ} (hc : 0 < c) (j : ℕ) (b K : ℝ) :
    let d := ((j:ℝ)+1)/c
    let F := fun t : ℝ => gammaProbe j d t * (b + K*(t-c)^2)
    IntegrableOn F (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), F t) = probeMass j d * (b + K*c^2/((j:ℝ)+1)) := by
  dsimp only
  let d := ((j:ℝ)+1)/c
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hd : 0 < d := div_pos hj hc
  have he : (fun t : ℝ => gammaProbe j d t * (b + K*(t-c)^2)) =
      (fun t => (b+K*c^2)*gammaProbe j d t + (-2*c*K)*gammaProbe (j+1) d t + K*gammaProbe (j+2) d t) := by
    funext t; simp only [gammaProbe, pow_succ t (j+1), pow_succ t j]; ring
  change IntegrableOn (fun t => gammaProbe j d t * _) _ ∧ (∫ t in Ioi (0:ℝ), gammaProbe j d t * _) = probeMass j d * _
  rw [he]
  have h0 := (gammaProbe_integrable j hd).const_mul (b+K*c^2)
  have h1 := (gammaProbe_integrable (j+1) hd).const_mul (-2*c*K)
  have h2 := (gammaProbe_integrable (j+2) hd).const_mul K
  refine ⟨(h0.add h1).add h2, ?_⟩
  have h01 : IntegrableOn (fun t => (b+K*c^2)*gammaProbe j d t + (-2*c*K)*gammaProbe (j+1) d t) (Ioi 0) := h0.add h1
  rw [integral_add h01 h2, integral_add h0 h1]
  simp only [integral_const_mul, gammaProbe_integral _ hd]
  rw [probeMass_succ (j+1), probeMass_succ j, Nat.cast_succ]
  dsimp only [d]; field_simp; ring

private lemma quadratic_majorant_of_negative {g : ℝ → ℝ} {c B : ℝ} (hg : ContinuousAt g c)
    (hB : ∀ t > 0, g t ≤ B) (hneg : g c < 0) :
    ∃ b K : ℝ, b < 0 ∧ ∀ t > 0, g t ≤ b + K*(t-c)^2 := by
  let b := g c / 2
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hg (-b) (by dsimp [b]; linarith)
  let K := (|B|+|b|+1) / δ^2
  have hK : 0 ≤ K := by positivity
  refine ⟨b,K, by dsimp [b]; linarith, fun t ht => ?_⟩
  by_cases h : |t-c| < δ
  · have h' : |g t - g c| < -b := by simpa [Real.dist_eq] using hclose (x := t) (by simpa [Real.dist_eq] using h)
    have hle := (abs_lt.mp h').2
    dsimp [b] at hle ⊢; linarith [mul_nonneg hK (sq_nonneg (t-c))]
  · have hs : δ^2 ≤ (t-c)^2 := by
      calc δ^2 ≤ |t-c|^2 := pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2
           _ = _ := sq_abs _
    have he : K*δ^2 = |B|+|b|+1 := div_mul_cancel₀ _ (pow_pos hδ 2).ne'
    linarith [mul_le_mul_of_nonneg_left hs hK, le_abs_self B, neg_le_abs b, hB t ht]

/-- A bounded observable continuous at `c > 0` is nonnegative there when its centered
    gamma averages are nonnegative at every natural order. -/
private lemma nonneg_of_gamma_averages {g : ℝ → ℝ} {c B : ℝ} (hc : 0 < c) (hg : ContinuousAt g c)
    (hB : ∀ t > 0, g t ≤ B)
    (havg : ∀ j : ℕ, let d := ((j:ℝ)+1)/c
      IntegrableOn (fun t => gammaProbe j d t * g t) (Ioi 0) ∧ 0 ≤ ∫ t in Ioi (0:ℝ), gammaProbe j d t * g t) :
    0 ≤ g c := by
  by_contra! hneg
  obtain ⟨b,K,hb,hbound⟩ := quadratic_majorant_of_negative hg hB hneg
  obtain ⟨j,hj⟩ := exists_nat_gt (K*c^2 / (-b))
  let d := ((j:ℝ)+1)/c
  have hpos : 0 < (j:ℝ)+1 := by positivity
  have hd : 0 < d := div_pos hpos hc
  have hm : 0 < probeMass j d := by unfold probeMass; positivity
  have hquad := gammaProbe_quadratic hc j b K
  have hle := setIntegral_mono_on (havg j).1 hquad.1 measurableSet_Ioi (fun t ht =>
    mul_le_mul_of_nonneg_left (hbound t ht) (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt ht) j)))
  have hsign := (havg j).2.trans hle
  rw [hquad.2] at hsign
  have hnon := nonneg_of_mul_nonneg_right hsign hm
  have hlt := (div_lt_iff₀ (neg_pos.mpr hb)).mp hj
  linarith [(le_div_iff₀ hpos).mp (show -b ≤ K*c^2/((j:ℝ)+1) by linarith)]

private def tiltedDensity (a q t : ℝ) := Real.exp (-t) * (t * fractionalLaplaceDensity a q t)

private lemma tiltedDensity_bounded {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ B : ℝ, ∀ t > 0, tiltedDensity a q t ≤ B := by
  obtain ⟨C,hC⟩ := fractionalLaplaceDensity_bound ha hq
  obtain ⟨m,hm⟩ := exists_nat_gt (2/a)
  refine ⟨|C| * (m.factorial:ℝ), fun t ht => ?_⟩
  have hpow : t^(2/a) * Real.exp (-t) ≤ (m.factorial:ℝ) := by
    by_cases h : 1 ≤ t
    · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h1 := Real.rpow_le_rpow_of_exponent_le h hm.le
      rw [Real.rpow_natCast] at h1
      have hf := (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp (Real.pow_div_factorial_le_exp t ht.le m)
      exact h1.trans (by simpa only [mul_comm] using hf)
    · have h1 := Real.rpow_le_one ht.le (le_of_lt (lt_of_not_ge h)) (by positivity : 0 ≤ 2/a)
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
      calc t^(2/a) * Real.exp (-t) ≤ 1 * Real.exp (-t) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
           _ ≤ 1 := by simpa using he
           _ ≤ _ := by exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos m)
  have hb := (le_abs_self (fractionalLaplaceDensity a q t)).trans (hC t ht)
  calc tiltedDensity a q t ≤ Real.exp (-t) * (t * (|C| * t^(2/a-1))) := by
         apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
         exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ht.le _))) ht.le
       _ = |C| * (t^(2/a) * Real.exp (-t)) := by rw [Real.rpow_sub_one ht.ne']; field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private lemma tiltedDensity_probe (a q d t : ℝ) (j : ℕ) :
    gammaProbe j d t * tiltedDensity a q t = Real.exp (-((1+d)*t)) * (t^(j+1) * fractionalLaplaceDensity a q t) := by
  rw [show -((1+d)*t) = -(d*t) + (-t) by ring, Real.exp_add, gammaProbe, tiltedDensity, pow_succ]; ring

private lemma tiltedDensity_probe_nonneg {a q c : ℝ} (ha : 0 < a) (hq : 0 < q) (hc : 0 < c)
    (hCM : CompletelyMonotone (fun z : ℝ => -fractionalRace a (q+1) (z^(-1/a)))) (j : ℕ) :
    let d := ((j:ℝ)+1)/c
    IntegrableOn (fun t => gammaProbe j d t * tiltedDensity a q t) (Ioi 0) ∧
      0 ≤ ∫ t in Ioi (0:ℝ), gammaProbe j d t * tiltedDensity a q t := by
  let d := ((j:ℝ)+1)/c
  have hd : 0 < 1+d := by dsimp only [d]; positivity
  dsimp only
  simp only [tiltedDensity_probe]
  refine ⟨fractionalLaplace_signedMoment_integrable ha hq (j+1) hd, ?_⟩
  have h := hCM.2 (j+1) (1+d) hd
  rw [fractionalRace_rescaled_add_one_signedDeriv ha hq (j+1) hd] at h
  exact nonneg_of_mul_nonneg_right h (one_div_pos.mpr ha)

/-- Necessity in §3. Gamma averages of the exponentially tilted continuous density are
    signed derivatives evaluated at `1 + (j+1)/c`, so they detect the sign at each `c`. -/
theorem fractionalLaplaceDensity_nonneg_of_completelyMonotone {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hCM : CompletelyMonotone (fun z : ℝ => -fractionalRace a (q+1) (z^(-1/a)))) :
    ∀ t > 0, 0 ≤ fractionalLaplaceDensity a q t := by
  obtain ⟨B,hB⟩ := tiltedDensity_bounded ha hq
  intro c hc
  have hD := (continuousOn_fractionalLaplaceDensity ha hq).continuousAt (Ioi_mem_nhds hc)
  have hg : ContinuousAt (tiltedDensity a q) c := by
    exact (show ContinuousAt (fun t : ℝ => Real.exp (-t)) c from (Real.continuous_exp.comp continuous_neg).continuousAt).mul
      (continuousAt_id.mul hD)
  have hG : 0 ≤ tiltedDensity a q c := nonneg_of_gamma_averages (g := tiltedDensity a q) hc hg hB
    (tiltedDensity_probe_nonneg ha hq hc hCM)
  change 0 ≤ Real.exp (-c) * (c * fractionalLaplaceDensity a q c) at hG
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hG (Real.exp_pos _)) hc

/-- Complete monotonicity is equivalent to pointwise nonnegativity of the displayed density. -/
theorem fractionalRace_rescaled_completelyMonotone_iff_density {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a (q+1) (z^(-1/a))) ↔
      ∀ t > 0, 0 ≤ fractionalLaplaceDensity a q t :=
  ⟨fractionalLaplaceDensity_nonneg_of_completelyMonotone ha hq,
    fractionalRace_rescaled_completelyMonotone_of_density_nonneg ha hq⟩

/-- The all-scale preceding-order sign criterion, for unrestricted positive real `a,q`. -/
theorem fractionalRace_rescaled_add_one_completelyMonotone_iff {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a (q+1) (z^(-1/a))) ↔
      ∀ X > 0, fractionalRace a q X ≤ 0 := by
  rw [fractionalRace_rescaled_completelyMonotone_iff_density ha hq]
  constructor
  · intro h X hX
    have ht := Real.rpow_pos_of_pos hX a
    have h' : 0 ≤ -fractionalRace a q ((X ^ a) ^ (1 / a)) := by
      simpa only [zero_mul] using (le_div_iff₀ ht).mp (h (X^a) ht)
    rw [← Real.rpow_mul hX.le, show a*(1/a) = 1 by field_simp, Real.rpow_one] at h'
    exact neg_nonneg.mp h'
  · exact fun h t ht => div_nonneg (neg_nonneg.mpr (h _ (Real.rpow_pos_of_pos ht _))) ht.le

end Fujii
