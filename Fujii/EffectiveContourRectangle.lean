import Fujii.EffectiveDisplacedLine
import Fujii.EffectiveTranslatedZeros

/-! The finite rectangle in Lemma 2.1, with the Mellin pole at zero and the
translated zeros of the mod-four beta function counted with analytic multiplicity. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace Fujii.EffectiveMangoldt

private lemma oddCharacter : chi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
  norm_num

/-- Above the first trivial zero every zero of beta is a member of `StripZero`. -/
lemma stripZero_of_beta_zero {w : ℂ} (hw : -1 < w.re) (hz : chi4.LFunction w = 0) :
    ∃ ρ : StripZero, w = ρ.val := by
  have hg : chi4.gammaFactor w ≠ 0 := by
    rw [oddCharacter.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [chi4.LFunction_eq_completed_div_gammaFactor w (.inr (by decide))] at hz
  have hc := (div_eq_zero_iff.mp hz).resolve_right hg
  apply (betaCompletion_zero_iff w).mp
  change (4:ℂ) ^ (w/2) * chi4.completedLFunction w = 0
  rw [hc, mul_zero]

private lemma gammaNumerator_analytic {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : -a < s.re) :
    AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z / (a : ℂ))) s := by
  have hg : AnalyticOnNhd ℂ Complex.Gamma rightHalfPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_rightHalfPlane
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n he
    have h := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at h
    change 0 < z.re at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (1 + s / (a : ℂ)) ∈ rightHalfPlane := by
    change 0 < (1 + s / (a : ℂ)).re
    rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
    have := (lt_div_iff₀ ha).mpr (show (-1:ℝ)*a < s.re by linarith)
    linarith
  exact (hg _ hp).comp (f := fun z : ℂ ↦ 1 + z / (a : ℂ)) (analyticAt_const.add analyticAt_id.div_const)

private lemma betaShift_analytic {u : ℝ} {s : ℂ} (hn : chi4.LFunction (s+u) ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ -logDeriv chi4.LFunction (z+u)) s := by
  have hb := analyticAt_beta (s+u)
  have hd : AnalyticAt ℂ (logDeriv chi4.LFunction) (s+u) := hb.deriv.div hb hn
  exact (hd.comp (f := fun z : ℂ ↦ z+u) (analyticAt_id.add analyticAt_const)).neg

private lemma expScale (y : ℝ) (s : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (z*y)) s :=
  ((Complex.differentiable_exp (𝕜 := ℂ)).analyticAt _).fun_comp (analyticAt_id.mul analyticAt_const)

private lemma continued_mero {a : ℝ} (ha : 0 < a) (u y : ℝ) {s : ℂ} (hs : -a < s.re) :
    MeromorphicAt (continuedIntegrand a u y) s := by
  have hb := analyticAt_beta (s+u)
  have hd : MeromorphicAt (logDeriv chi4.LFunction) (s+u) := hb.deriv.meromorphicAt.div hb.meromorphicAt
  have ht := hd.comp_analyticAt (g := fun z : ℂ ↦ z+u) (x := s) (analyticAt_id.add analyticAt_const)
  exact (ht.neg.mul ((gammaNumerator_analytic ha hs).meromorphicAt.div analyticAt_id.meromorphicAt)).mul
    (expScale y s).meromorphicAt

private lemma continued_analytic {a u : ℝ} (ha : 0 < a) (y : ℝ) {s : ℂ} (hs : -a < s.re)
    (hs₀ : s ≠ 0) (hn : chi4.LFunction (s+u) ≠ 0) : AnalyticAt ℂ (continuedIntegrand a u y) s :=
  ((betaShift_analytic hn).mul ((gammaNumerator_analytic ha hs).div analyticAt_id hs₀)).mul (expScale y s)

private lemma translated_coefficient (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a)
    (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) (ρ : StripZero) :
    Tendsto (fun s : ℂ ↦ (s-(ρ.val-u)) * continuedIntegrand a u y s)
      (𝓝[≠] (ρ.val-u)) (𝓝 (translatedResidue a u y ρ)) := by
  let p := ρ.val - (u : ℂ)
  have hshift : Tendsto (fun s : ℂ ↦ s+u) (𝓝[≠] p) (𝓝[≠] ρ.val) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : ContinuousAt (fun s : ℂ ↦ s+(u:ℂ)) p := by fun_prop
      simpa only [p, sub_add_cancel] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun he ↦ hs (eq_sub_of_add_eq he)
  have hp : -a < p.re := by simp only [p, sub_re, ofReal_re, re_stripZero hRH]; linarith [hu.2]
  have hM : AnalyticAt ℂ (continuedSymbol a) p :=
    (gammaNumerator_analytic (by linarith) hp).div analyticAt_id (translated_zero_ne hRH ρ u)
  have h := ((((tendsto_mul_logDeriv_beta ρ).comp hshift).neg).mul
    (hM.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul
    ((expScale y p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply h.congr (fun s ↦ ?_)
  dsimp [Function.comp_def, continuedIntegrand, p]
  ring

/-- A beta zero contributes exactly Kuhn's signed, multiplicity-weighted coefficient. -/
theorem residue_continuedIntegrand_translated (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a)
    (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) (ρ : StripZero) :
    residue (continuedIntegrand a u y) (ρ.val-u) = translatedResidue a u y ρ :=
  residue_eq_of_tendsto (translated_coefficient hRH ha hu y ρ)

private lemma order_ge_neg_one {f : ℂ → ℂ} {p c : ℂ} (hm : MeromorphicAt f p)
    (ht : Tendsto (fun s ↦ (s-p)*f s) (𝓝[≠] p) (𝓝 c)) : (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hsub : MeromorphicAt (fun s : ℂ ↦ s-p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hsub.mul hm)).mp ⟨c, ht⟩
  rw [meromorphicOrderAt_mul hsub hm, meromorphicOrderAt_id_sub_const] at h
  cases he : meromorphicOrderAt f p with
  | top => exact le_top
  | coe k =>
    rw [he, ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
    exact WithTop.coe_le_coe.mpr (by omega)

private lemma order_at_mellin_pole {a u : ℝ} (ha : 0 < a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    (-1 : ℤ) ≤ meromorphicOrderAt (continuedIntegrand a u y) 0 := by
  have hn : chi4.LFunction ((0 : ℂ)+u) ≠ 0 := by
    rw [zero_add]
    rcases hu.1.eq_or_lt with h | h
    · subst u; simp [beta_at_zero]
    · exact Complex.ne_zero_of_re_pos (beta_re_pos_of_real_pos h)
  have hp : -a < (0:ℂ).re := by simpa using neg_lt_zero.mpr ha
  have h := (((betaShift_analytic hn).mul (gammaNumerator_analytic ha hp)).mul
    (expScale y 0)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
  apply order_ge_neg_one (continued_mero ha u y hp) (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  dsimp [continuedIntegrand, continuedSymbol]
  field_simp [hz']; ring

private def translateZero (u : ℝ) : StripZero ↪ ℂ where
  toFun ρ := ρ.val-u
  inj' := fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h)

/-- The rectangle from `-u-1/2` to `2` crosses the Mellin pole and precisely the
translated strip zeros with ordinates in the chosen height interval. -/
theorem effectiveContour_rectangle (hRH : RH4) {a u T : ℝ} (ha : 10 ≤ a)
    (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) (hT : 0 < T)
    (havoid : ∀ ρ : StripZero, ρ.val.im ≠ -T ∧ ρ.val.im ≠ T) :
    RectangleIntegral' (continuedIntegrand a u y) (vertical (-u-1/2) (-T)) (vertical 2 T) =
      -logDeriv chi4.LFunction (u:ℂ) + ∑ ρ ∈ stripZerosIn (-T) T, translatedResidue a u y ρ := by
  classical
  let l := -u-1/2
  let R := Rectangle (vertical l (-T)) (vertical 2 T)
  let f := continuedIntegrand a u y
  let P : Set ℂ := {s | meromorphicOrderAt f s < 0}
  let S := (stripZerosIn (-T) T).map (translateZero u)
  let K := insert (0:ℂ) S
  have hl : l < 0 := by dsimp only [l]; linarith [hu.1]
  have hl' : l ≤ 2 := by linarith
  have ht : -T ≤ T := by linarith
  have hmem {s : ℂ} : s ∈ R ↔ s.re ∈ Icc l 2 ∧ s.im ∈ Icc (-T) T := by
    simp only [R, Rectangle, vertical_re, vertical_im, uIcc_of_le hl', uIcc_of_le ht, mem_reProdIm]
  have hγ {s : ℂ} (hs : s ∈ R) : -a < s.re := by
    have := (hmem.mp hs).1.1; dsimp only [l] at this; linarith [hu.2]
  have hβ {s : ℂ} (hs : s ∈ R) : -1 < (s+u).re := by
    have := (hmem.mp hs).1.1; dsimp only [l] at this; simp; linarith
  have hmero {s : ℂ} (hs : s ∈ R) : MeromorphicAt f s := continued_mero (by linarith) u y (hγ hs)
  have candidates {s : ℂ} (hs : s ∈ R) (hp : s ∈ P) : s ∈ K := by
    by_cases h : s = 0
    · exact Finset.mem_insert.mpr (.inl h)
    · have hz : chi4.LFunction (s+u) = 0 := by
        by_contra hn
        exact (show meromorphicOrderAt f s < 0 from hp).not_ge
          (continued_analytic (by linarith) y (hγ hs) h hn).meromorphicOrderAt_nonneg
      obtain ⟨ρ, he⟩ := stripZero_of_beta_zero (hβ hs) hz
      have hp' : ρ.val - (u:ℂ) = s := by rw [← he, add_sub_cancel_right]
      have hρ : ρ ∈ stripZerosIn (-T) T := mem_stripZerosIn.mpr (by rw [← he]; simpa using (hmem.mp hs).2)
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨ρ, hρ, hp'⟩)
  have inside {s : ℂ} (hs : s ∈ K) : s ∈ R := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · apply hmem.mpr; simp only [zero_re, zero_im, mem_Icc]; exact ⟨⟨hl.le, by norm_num⟩, ⟨by linarith,hT.le⟩⟩
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp (show _ ∈ S from hs)
      apply hmem.mpr
      change (ρ.val-(u:ℂ)).re ∈ Icc l 2 ∧ (ρ.val-(u:ℂ)).im ∈ Icc (-T) T
      simp only [sub_re, ofReal_re, re_stripZero hRH, sub_im, ofReal_im, sub_zero]
      exact ⟨⟨by dsimp only [l]; linarith, by linarith [hu.1]⟩, mem_stripZerosIn.mp hρ⟩
  have simple : HasSimplePolesOn f R := by
    intro s hs
    by_cases hp : s ∈ P
    · rcases Finset.mem_insert.mp (candidates hs hp) with rfl | hz
      · exact order_at_mellin_pole (by linarith) hu y
      · obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp (show _ ∈ S from hz)
        exact order_ge_neg_one (hmero hs) (translated_coefficient hRH ha hu y ρ)
    · exact (WithTop.coe_le_coe.mpr (by decide : (-1:ℤ) ≤ 0)).trans (le_of_not_gt hp)
  have border : Disjoint (RectangleBorder (vertical l (-T)) (vertical 2 T)) P := by
    apply Set.disjoint_left.mpr
    intro s hs hp
    have hk := candidates (rectangleBorder_subset_rectangle _ _ hs) hp
    have sides : s.im = -T ∨ s.re = 2 ∨ s.im = T ∨ s.re = l := by
      simp only [RectangleBorder, vertical_re, vertical_im, mem_union, mem_reProdIm, mem_singleton_iff] at hs
      rcases hs with (((h | h) | h) | h)
      · exact .inl h.2
      · exact .inr (.inr (.inr h.1))
      · exact .inr (.inr (.inl h.2))
      · exact .inr (.inl h.1)
    rcases Finset.mem_insert.mp hk with rfl | hz
    · simp only [zero_im, zero_re] at sides; rcases sides with h|h|h|h <;> linarith
    · obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp (show _ ∈ S from hz)
      change (ρ.val-(u:ℂ)).im = -T ∨ (ρ.val-(u:ℂ)).re = 2 ∨ (ρ.val-(u:ℂ)).im = T ∨ (ρ.val-(u:ℂ)).re = l at sides
      simp only [sub_re, ofReal_re, re_stripZero hRH, sub_im, ofReal_im, sub_zero] at sides
      rcases sides with hb|hr|ht'|hl''
      · exact (havoid ρ).1 hb
      · linarith [hu.1]
      · exact (havoid ρ).2 ht'
      · dsimp only [l] at hl''; linarith
  have hsub : R ∩ P ⊆ (K : Set ℂ) := fun _ hs ↦ candidates hs.1 hs.2
  have hset : R ∩ P = (K : Set ℂ) ∩ P :=
    Set.Subset.antisymm (fun _ hs ↦ ⟨hsub hs,hs.2⟩) (fun _ hs ↦ ⟨inside hs.1,hs.2⟩)
  have he := RectangleIntegral'_eq_sumResiduesIn (f := f) (z := vertical l (-T)) (w := vertical 2 T)
    (by simpa using hl') (by simpa using ht) (fun _ hs ↦ hmero hs) border (K.finite_toSet.subset hsub) simple
  have extend := sumResiduesIn_inter_eq_of_set_eq (F := f) hset
    (fun _ hk hp ↦ residue_eq_zero_of_not_pole_of_meromorphicAt (hmero (inside hk)) (le_of_not_gt hp))
  have h0 : (0:ℂ) ∉ S := by
    intro h; obtain ⟨ρ, _, he⟩ := Finset.mem_map.mp h; exact translated_zero_ne hRH ρ u he
  change RectangleIntegral' f _ _ = _
  rw [he, extend, sumResiduesIn, Finset.tsum_subtype', Finset.sum_insert h0, Finset.sum_map]
  change residue (continuedIntegrand a u y) 0 + _ = _
  rw [residue_continuedIntegrand_zero a hu y]
  congr 1
  exact Finset.sum_congr rfl (fun ρ _ ↦ residue_continuedIntegrand_translated hRH ha hu y ρ)

end Fujii.EffectiveMangoldt
