import Fujii.EffectiveContourBounds
import Fujii.InfiniteShift

/-! The exact normalized Mellin contour shift for the Mangoldt term of Lemma 2.1. -/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace Fujii.EffectiveMangoldt

private def horizontalGap (t : ℝ) := 1 / (4*betaLogCountConstant*Real.log (2+|t|))

private lemma horizontalGap_pos (t : ℝ) : 0 < horizontalGap t := by
  unfold horizontalGap
  positivity [betaLogCountConstant_pos,Real.log_pos (show 1 < 2+|t| by linarith [abs_nonneg t])]

private lemma inverse_horizontalGap_le (t : ℝ) : 1/horizontalGap t ≤ (8*betaLogCountConstant)*(1+|t|) := by
  simp only [horizontalGap,one_div_one_div]
  have h := (Real.log_le_self (by positivity : 0 ≤ 2+|t|)).trans
    (show 2+|t| ≤ 2*(1+|t|) by linarith [abs_nonneg t])
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*betaLogCountConstant by positivity [betaLogCountConstant_pos])]

/-- The shift by `a` puts the Gamma numerator on a fixed positive strip. The chosen
horizontal heights are at least `1/4` in absolute value, so division by `s` costs at most four. -/
private lemma horizontal_symbol_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc (10:ℝ) 45,
    ∀ σ ∈ Icc (-(5/2:ℝ)) 2, ∀ t : ℝ, 1/4 ≤ |t| →
    ‖continuedSymbol a (vertical σ t)‖ ≤ B / (1+|t|)^5 := by
  obtain ⟨M,hM,hm⟩ := mellinSymbol_polyBound_box (a₀:=10) (a₁:=45) (r₀:=1) (r₁:=1) (l:=7) (b:=47)
    (by norm_num) one_pos (by norm_num) 5
  refine ⟨180*M, by positivity, fun a ha σ hσ t ht ↦ ?_⟩
  have ha₀ : 0 < a := by linarith [ha.1]
  have haN : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hs : σ+a ∈ Icc (7:ℝ) 47 := ⟨by linarith [hσ.1,ha.1], by linarith [hσ.2,ha.2]⟩
  have harg : (vertical σ t + (a:ℂ))/(a:ℂ) = 1 + vertical σ t/(a:ℂ) := by rw [add_div,div_self haN,add_comm]
  have hpos : 0 < (vertical σ t + (a:ℂ)).re := by rw [vertical_add_real,vertical_re]; linarith [hs.1]
  have he : continuedSymbol a (vertical σ t) = (a:ℂ) * mellinSymbol a 1 (vertical (σ+a) t) / vertical σ t := by
    rw [← vertical_add_real σ t a, mellinSymbol_one ha₀ hpos, harg, continuedSymbol,
      ← mul_div_assoc, mul_div_cancel_left₀ _ haN]
  have denom : 1/4 ≤ ‖vertical σ t‖ := ht.trans (by simpa using Complex.abs_im_le_norm (vertical σ t))
  rw [he,norm_div,norm_mul,Complex.norm_of_nonneg ha₀.le]
  have hmul := mul_le_mul ha.2 (hm a ha 1 ⟨le_rfl,le_rfl⟩ _ hs t) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 45)
  calc _ ≤ (45*(M/(1+|t|)^5))/(1/4) := div_le_div₀ (by positivity) hmul (by norm_num) denom
       _ = _ := by ring

/-- One sequence of heights works on both sides of the real axis for every allowed
exponent, translation, and scale. Its finite rectangles have no boundary zero. -/
theorem effectiveContour_horizontal_limits (hRH : RH4) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n, 0 < T n) ∧
      (∀ n (ρ : StripZero), ρ.val.im ≠ -T n ∧ ρ.val.im ≠ T n) ∧
      ∀ {a u y : ℝ}, a ∈ Icc (10:ℝ) 45 → u ∈ Icc (0:ℝ) 2 → 0 ≤ y →
        Tendsto (fun n ↦ HIntegral (continuedIntegrand a u y) (-u-1/2) 2 (T n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ HIntegral (continuedIntegrand a u y) (-u-1/2) 2 (-T n)) atTop (𝓝 0) := by
  obtain ⟨T,_,hT,hsep⟩ := exists_beta_avoiding_truncations hRH
  have hquarters (n : ℕ) : 1/4 ≤ T n := by linarith only [(hsep n).1.1,Nat.cast_nonneg (α:=ℝ) n]
  have hpos (n : ℕ) : 0 < T n := lt_of_lt_of_le (by norm_num) (hquarters n)
  have avoid (n : ℕ) (ρ : StripZero) : ρ.val.im ≠ -T n ∧ ρ.val.im ≠ T n := by
    have h (he : ρ.val.im = T n ∨ ρ.val.im = -T n) : False := by
      have hh := (hsep n).2 ρ.val he ρ 0
      exact (horizontalGap_pos (T n)).not_ge (by simpa only [horizontalGap,ofReal_zero,sub_zero,sub_self,norm_zero] using hh)
    exact ⟨fun e ↦ h (.inr e), fun e ↦ h (.inl e)⟩
  refine ⟨T,hT,hpos,avoid,fun {a u y} ha hu hy ↦ ?_⟩
  obtain ⟨C,hC,hβ⟩ := effectiveContour_beta_bound hRH (show 0 ≤ 8*betaLogCountConstant by positivity [betaLogCountConstant_pos])
  obtain ⟨B,hB,hM⟩ := horizontal_symbol_bound
  let l := -u-1/2
  let A := C*B*Real.exp (2*y)
  have hl : l ≤ 2 := by dsimp only [l]; linarith [hu.1]
  have bound (n : ℕ) (t : ℝ) (he : t = T n ∨ t = -T n) :
      ‖HIntegral (continuedIntegrand a u y) l 2 t‖ ≤ A*(1+T n)^(-(2:ℝ))*|2-l| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    have hσ' : l ≤ σ ∧ σ ≤ 2 := by simpa only [uIcc_of_le hl,mem_Icc] using uIoc_subset_uIcc hσ
    have habs : |t| = T n := he.elim (fun h ↦ by rw [h, abs_of_pos (hpos n)])
      (fun h ↦ by rw [h,abs_neg,abs_of_pos (hpos n)])
    have hβ' := hβ (σ:=σ+u) (t:=t) (η:=horizontalGap t)
      ⟨by dsimp only [l] at hσ'; linarith [hσ'.1],by linarith [hσ'.2,hu.2]⟩
      (horizontalGap_pos t) (inverse_horizontalGap_le t) (fun ρ ↦ by
        simpa only [horizontalGap,habs,abs_of_pos (hpos n),ofReal_zero,sub_zero] using
          (hsep n).2 (vertical (σ+u) t) (by simpa only [vertical_im] using he) ρ 0)
    have hm := hM a ha σ ⟨by dsimp only [l] at hσ'; linarith [hσ'.1,hu.2],hσ'.2⟩ t (habs ▸ hquarters n)
    have hp := mul_le_mul hβ' hm (norm_nonneg _) ((norm_nonneg _).trans hβ')
    have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ'.2 hy)
    change ‖continuedIntegrand a u y (vertical σ t)‖ ≤ _
    have hn : ‖continuedIntegrand a u y (vertical σ t)‖ = ‖logDeriv chi4.LFunction (vertical (σ+u) t)‖ *
        ‖continuedSymbol a (vertical σ t)‖ * Real.exp (σ*y) := by simp [continuedIntegrand, Complex.norm_exp]
    rw [hn]
    apply (mul_le_mul hp hE (Real.exp_pos _).le (by positivity)).trans_eq
    rw [habs, Real.rpow_neg (by linarith [hpos n] : 0 ≤ 1+T n), Real.rpow_two]
    dsimp only [A]
    have hbase : 1 + T n ≠ 0 := by linarith [hpos n]
    field_simp [hbase]
  have hlim : Tendsto (fun n ↦ A*(1+T n)^(-(2:ℝ))*|2-l|) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2:ℝ))).comp (tendsto_atTop_add_const_left atTop 1 hT)
    simpa only [Function.comp_def,mul_zero,zero_mul] using (h.const_mul A).mul_const |2-l|
  exact ⟨squeeze_zero_norm' (.of_forall fun n ↦ bound n _ (.inl rfl)) hlim,
    squeeze_zero_norm' (.of_forall fun n ↦ bound n _ (.inr rfl)) hlim⟩

set_option maxHeartbeats 1600000 in
private lemma rectangle_limit {f : ℂ → ℂ} {l b : ℝ} {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (ht : Tendsto (fun n ↦ HIntegral f l b (T n)) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ HIntegral f l b (-T n)) atTop (𝓝 0))
    (hl : Integrable (fun t ↦ f (vertical l t))) (hr : Integrable (fun t ↦ f (vertical b t))) :
    Tendsto (fun n ↦ RectangleIntegral' f (vertical l (-T n)) (vertical b (T n))) atTop
      (𝓝 (VerticalIntegral' f b - VerticalIntegral' f l)) := by
  have hneg : Tendsto (fun n ↦ -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  have hv₁ := (intervalIntegral_tendsto_integral hl hneg hT).const_smul I
  have hv₂ := (intervalIntegral_tendsto_integral hr hneg hT).const_smul I
  have h := (((hb.sub ht).add hv₂).sub hv₁).const_smul (1/(2*(Real.pi:ℂ)*I))
  simp only [RectangleIntegral', RectangleIntegral, vertical_re, vertical_im, VIntegral,
    VerticalIntegral', VerticalIntegral, smul_sub]
  simpa only [vertical, sub_self, zero_add, smul_sub] using h

/-- Lemma 2.1's pointwise shift, in the form taken by `mangoldtUpperAt_of_shift`.
The normalized inversion integral is the displaced line plus the pole at zero and
the absolutely summable series of signed, multiplicity-weighted translated residues. -/
theorem effectiveContour_shift (hRH : RH4) {a y : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hy : 0 ≤ y) :
    ∀ u ∈ Icc (0:ℝ) 2, startingLine a y u =
      VerticalIntegral' (continuedIntegrand a u y) (-u-1/2) - logDeriv chi4.LFunction (u:ℂ) +
        ∑' ρ : StripZero, translatedResidue a u y ρ := by
  obtain ⟨T,hT,hpos,havoid,horiz⟩ := effectiveContour_horizontal_limits hRH
  intro u hu
  obtain ⟨ht,hb⟩ := horiz ⟨ha,ha'⟩ hu hy
  have ha₀ : 0 < a := by linarith
  have hfun : (fun t ↦ continuedIntegrand a u y (vertical 2 t)) =
      (fun t ↦ shiftedIntegrand a 1 u y (vertical 2 t)) :=
    funext fun _ ↦ continuedIntegrand_eq_start ha₀ u y (by norm_num)
  have hr : Integrable (fun t ↦ continuedIntegrand a u y (vertical 2 t)) := by
    rw [hfun]
    exact shiftedLine_integrable hRH ha₀ one_pos ⟨by norm_num, le_rfl⟩ hu.1
      (by linarith only [le_abs_self (2+u-1/2),hu.1]) y
  have hs : VerticalIntegral' (continuedIntegrand a u y) 2 = startingLine a y u := by
    simp only [startingLine,verticalIntegral_normalized]
    exact congrArg (fun f : ℝ → ℂ ↦ (1/(2*Real.pi):ℝ) • ∫ t, f t) hfun
  have hrect := rectangle_limit hT ht hb (displacedLine_integrable ha ha' hu y) hr
  have he (n : ℕ) := effectiveContour_rectangle hRH ha hu y (hpos n) (havoid n)
  simp_rw [he] at hrect
  have hsum : Tendsto (fun n ↦ ∑ ρ ∈ stripZerosIn (-T n) (T n), translatedResidue a u y ρ) atTop
      (𝓝 (∑' ρ, translatedResidue a u y ρ)) :=
    (translatedResidue_absSummable hRH ha hu y).of_norm.hasSum.comp
      (tendsto_stripZerosIn (tendsto_neg_atTop_atBot.comp hT) hT)
  have h := tendsto_nhds_unique hrect (tendsto_const_nhds.add hsum)
  rw [hs] at h
  linear_combination h

end Fujii.EffectiveMangoldt
