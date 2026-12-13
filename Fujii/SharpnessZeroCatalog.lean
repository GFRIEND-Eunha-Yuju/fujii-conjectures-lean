import Fujii.SharpnessFineTail
import Fujii.BetaZeroMassOne
import Fujii.KernelReality

/-! # Sign-changing brackets for the Dirichlet beta function

The real Hardy function below uses the phase from `numerics/fine/verify.py`.
A strict sign change gives a critical-line zero in the *open* bracket. Comparing the
number of disjoint brackets with the sum of analytic multiplicities over the full
positive strip window makes the catalog exhaustive and every entry simple. The window
includes height 1127. All analytic and finite-set arguments work without `RH4`.
-/
noncomputable section
open Complex Set Finset
open scoped ComplexConjugate
namespace Fujii.SharpnessZeroCatalog

/-- The Hurwitz difference used to evaluate beta on the counting contour and the critical line. -/
theorem beta_eq_hurwitz_difference (s : ℂ) :
    chi4.LFunction s = Complex.exp (-s * (Real.log 4 : ℂ)) *
      (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
       HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) := by
  have hχ (n : ZMod 4) : chi4 n = ((ZMod.χ₄ n : ℤ) : ℂ) := rfl
  have h0 : chi4 0 = 0 := by rw [hχ, show ZMod.χ₄ (0 : ZMod 4) = 0 by decide]; norm_num
  have h3 : chi4 3 = -1 := by rw [hχ, show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]; norm_num
  have h2 : chi4 2 = 0 := by rw [hχ, show ZMod.χ₄ (2 : ZMod 4) = 0 by decide]; norm_num
  have hu : (univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [DirichletCharacter.LFunction, ZMod.LFunction, hu]
  simp only [Nat.cast_ofNat, sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset _)),
    sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset _)),
    sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset _)), sum_singleton,
    h0, map_one, h2, h3, zero_mul, one_mul, neg_one_mul, zero_add,
    ZMod.toAddCircle_apply, show (1 : ZMod 4).val = 1 by decide,
    show (3 : ZMod 4).val = 3 by decide, Nat.cast_one, ← sub_eq_add_neg]
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0)]
  have hlog : Complex.log 4 = (Real.log 4 : ℂ) := by simp
  rw [hlog, mul_comm _ (-s)]
  simp only [sub_eq_add_neg, zero_add]

/-- The conductor-four theta angle, with the holomorphic log-Gamma normalized at one. -/
def betaTheta (t : ℝ) : ℝ :=
  Real.log (4 / Real.pi) * t / 2 + (logGamma (vertical (3 / 4) (t / 2))).im

/-- The real Hardy value used at the rational bracket endpoints. -/
def betaHardy (t : ℝ) : ℝ :=
  (chi4.LFunction (vertical (1/2) t) * Complex.exp ((betaTheta t : ℂ) * I)).re

private def archLog (s : ℂ) : ℂ :=
  (Real.log 4 : ℂ) * (s / 2) - (Real.log Real.pi : ℂ) * ((s + 1) / 2) + logGamma ((s + 1) / 2)

private lemma gammaArg_pos {s : ℂ} (hs : 0 < s.re) : 0 < ((s + 1) / 2).re := by
  simp; linarith

private lemma completion_eq {s : ℂ} (hs : 0 < s.re) :
    betaCompletion s = Complex.exp (archLog s) * chi4.LFunction s := by
  have hodd : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 by decide]; norm_num
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hC := (eq_div_iff (GBLinnikMajorAnalyticCompletedZeros.Primitive.gamma_nonzero chi4 hs)).mp
    (chi4.LFunction_eq_completed_div_gammaFactor s (.inl hs0))
  have h4 : Complex.log 4 = (Real.log 4 : ℂ) := by simp
  rw [betaCompletion, GBLinnikMajorAnalyticCompletedZeros.Primitive.completion, ← hC,
    hodd.gammaFactor_def, Gammaℝ_def, archLog, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
    exp_logGamma (gammaArg_pos hs)]
  simp only [Nat.cast_ofNat, Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), h4,
    ← Complex.ofReal_log Real.pi_pos.le, neg_div, mul_neg]
  ring

private lemma archLog_conj {s : ℂ} (hs : 0 < s.re) : archLog (conj s) = conj (archLog s) := by
  have h : (conj s + 1) / 2 = conj ((s + 1) / 2) := by simp [Complex.conj_ofNat]
  have hg : logGamma ((conj s + 1) / 2) = conj (logGamma ((s + 1) / 2)) := by
    rw [h, logGamma_conj (gammaArg_pos hs)]
  simp only [archLog, hg, map_add, map_sub, map_mul, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_ofNat]

private lemma completion_critical_real (t : ℝ) :
    conj (betaCompletion (vertical (1/2) t)) = betaCompletion (vertical (1/2) t) := by
  let s := vertical (1/2) t
  have hs : 0 < s.re := by norm_num [s]
  have href : conj s = 1 - s := by apply Complex.ext <;> simp [s, Complex.sub_re, Complex.sub_im]; ring
  have hsq : chi4 ^ 2 = 1 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one
  change conj (betaCompletion s) = betaCompletion s
  calc conj (betaCompletion s) = betaCompletion (conj s) := by
         rw [completion_eq hs, map_mul, ← Complex.exp_conj, ← archLog_conj hs,
           ← LeanLab.PNTPort.DirichletZF.LFunction_conj chi4_ne_one hsq s, completion_eq (by simpa using hs)]
       _ = betaCompletion s := by rw [href, betaCompletion_reflect, beta_rootNumber_one, one_mul]

private lemma archLog_critical_im (t : ℝ) : (archLog (vertical (1/2) t)).im = betaTheta t := by
  have harg : (vertical (1/2) t + 1) / 2 = vertical (3/4) (t/2) := by
    apply Complex.ext <;> simp
    ring
  rw [archLog, betaTheta, harg, Real.log_div (by norm_num) Real.pi_ne_zero]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, div_ofNat_im, vertical_im]
  ring

/-- The phase-rotated beta value is real, including at zeros. -/
theorem ofReal_betaHardy (t : ℝ) :
    (betaHardy t : ℂ) = chi4.LFunction (vertical (1/2) t) * Complex.exp ((betaTheta t : ℂ) * I) := by
  let s := vertical (1/2) t
  let v := chi4.LFunction s * Complex.exp ((betaTheta t : ℂ) * I)
  let c := Real.exp (archLog s).re
  have hC : betaCompletion s = (c : ℂ) * v := by
    rw [completion_eq (by norm_num [s]), ← Complex.re_add_im (archLog s), Complex.exp_add,
      archLog_critical_im, ← Complex.ofReal_exp]
    dsimp only [c, v]; ring
  have hr := completion_critical_real t
  change conj (betaCompletion s) = betaCompletion s at hr
  rw [hC, map_mul, Complex.conj_ofReal] at hr
  exact Complex.conj_eq_iff_re.mp (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hr)

/-- The Hardy zeros are exactly the beta zeros on the critical line. -/
theorem betaHardy_zero_iff (t : ℝ) : betaHardy t = 0 ↔ chi4.LFunction (vertical (1/2) t) = 0 := by
  rw [← Complex.ofReal_eq_zero, ofReal_betaHardy, mul_eq_zero]
  exact or_iff_left (Complex.exp_ne_zero _)

private lemma vertical_analytic (a b : ℝ) (t : ℝ) : AnalyticAt ℝ (fun x : ℝ ↦ vertical a (x * b)) t := by
  exact analyticAt_const.add (((Complex.ofRealCLM.analyticAt _).comp
    (analyticAt_id.mul analyticAt_const)).mul analyticAt_const)

/-- Real analyticity of the conductor-four theta angle on the whole ordinate axis. -/
theorem analyticAt_betaTheta (t : ℝ) : AnalyticAt ℝ betaTheta t := by
  have hv : AnalyticAt ℝ (fun x : ℝ ↦ vertical (3/4) (x/2)) t := by
    simpa only [div_eq_mul_inv] using vertical_analytic (3/4) (2:ℝ)⁻¹ t
  have hg := (analyticOnNhd_logGamma (vertical (3/4) (t/2)) (by norm_num [rightHalfPlane])).restrictScalars (𝕜 := ℝ)
  have hlin : AnalyticAt ℝ (fun x : ℝ ↦ Real.log (4 / Real.pi) * x / 2) t :=
    (analyticAt_const.mul analyticAt_id).div_const
  have hlog : AnalyticAt ℝ (fun x : ℝ ↦ logGamma (vertical (3/4) (x/2))) t :=
    hg.fun_comp_of_eq hv rfl
  exact hlin.fun_add ((Complex.imCLM.analyticAt _).fun_comp hlog)

-- Keep higher-order unification from reducing the Dirichlet L-function, Gamma and the
-- noncomputable real and complex exponentials while composing these analytic maps.
attribute [local irreducible] DirichletCharacter.LFunction betaTheta betaHardy Complex.exp

/-- The real-valued beta Hardy function is real analytic and admits the intermediate value theorem. -/
theorem analyticAt_betaHardy (t : ℝ) : AnalyticAt ℝ betaHardy t := by
  have hv : AnalyticAt ℝ (vertical (1/2)) t := by simpa only [mul_one] using vertical_analytic (1/2) 1 t
  have hL : AnalyticAt ℝ (fun x ↦ chi4.LFunction (vertical (1/2) x)) t :=
    ((analyticAt_beta (vertical (1/2) t)).restrictScalars (𝕜 := ℝ)).fun_comp_of_eq hv rfl
  have hθ : AnalyticAt ℝ (fun x ↦ (betaTheta x : ℂ) * I) t :=
    ((Complex.ofRealCLM.analyticAt _).fun_comp (analyticAt_betaTheta t)).fun_mul analyticAt_const
  have he : AnalyticAt ℝ (fun x ↦ Complex.exp ((betaTheta x : ℂ) * I)) t :=
    (((Complex.differentiable_exp (𝕜 := ℂ)).analyticAt _).restrictScalars (𝕜 := ℝ)).fun_comp hθ
  unfold betaHardy
  exact (Complex.reCLM.analyticAt _).fun_comp (hL.fun_mul he)

theorem continuous_betaHardy : Continuous betaHardy :=
  continuous_iff_continuousAt.mpr fun t ↦ (analyticAt_betaHardy t).continuousAt

private theorem exists_zero_Ioo {f : ℝ → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (hf : ContinuousOn f (Set.Icc lo hi)) (hsign : f lo * f hi < 0) :
    ∃ t ∈ Set.Ioo lo hi, f t = 0 := by
  rcases mul_neg_iff.mp hsign with h | h
  · have hz : (0 : ℝ) ∈ Set.Ioo (f hi) (f lo) := ⟨h.2, h.1⟩
    exact intermediate_value_Ioo' hlt.le hf hz
  · have hz : (0 : ℝ) ∈ Set.Ioo (f lo) (f hi) := h
    exact intermediate_value_Ioo hlt.le hf hz

/-- A strict sign change in either orientation gives a beta zero strictly inside the bracket. -/
theorem exists_stripZero_of_signChange {lo hi : ℝ} (hlt : lo < hi)
    (hsign : betaHardy lo * betaHardy hi < 0) :
    ∃ z : StripZero, z.val.re = 1/2 ∧ z.val.im ∈ Set.Ioo lo hi := by
  obtain ⟨t, ht, h0⟩ := exists_zero_Ioo (f := betaHardy) (lo := lo) (hi := hi)
    hlt continuous_betaHardy.continuousOn hsign
  exact ⟨⟨vertical (1/2) t, by norm_num, by norm_num, (betaHardy_zero_iff t).mp h0⟩,
    vertical_re _ _, by simpa only [vertical_im] using ht⟩

/-- Every strip zero with `0 < im ≤ 1127`, including any off the critical line. -/
def positiveStripWindow : Finset StripZero := SharpnessFine.window.filter (fun z ↦ 0 < z.val.im)

@[simp] theorem mem_positiveStripWindow {z : StripZero} :
    z ∈ positiveStripWindow ↔ 0 < z.val.im ∧ z.val.im ≤ 1127 := by
  simp only [positiveStripWindow, mem_filter, SharpnessFine.window, mem_stripZerosIn, Set.mem_Icc]
  constructor
  · exact fun h ↦ ⟨h.2, h.1.2⟩
  · rintro ⟨hp, ht⟩; exact ⟨⟨by linarith, ht⟩, hp⟩

/-- There is no real strip zero, so the project's *closed* count is the positive count. -/
theorem positiveStripWindow_eq : positiveStripWindow = stripZerosIn 0 1127 := by
  ext z
  rw [mem_positiveStripWindow, mem_stripZerosIn, Set.mem_Icc]
  exact and_congr_left' ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (stripZero_im_ne_zero z).symm⟩

/-- Sign changes alone construct distinct located zeros. A contour count is needed only for
exhaustion and simplicity. The endpoints may touch 0 or 1127 because the brackets are open. -/
theorem exists_isolates {n : ℕ} {lo hi : Fin n → ℝ}
    (hb : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1127)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j))))
    (hsign : ∀ i, betaHardy (lo i) * betaHardy (hi i) < 0) :
    ∃ root : Fin n ↪ StripZero, ∀ i, root i ∈ positiveStripWindow ∧
      (root i).val.re = 1/2 ∧ (root i).val.im ∈ Set.Ioo (lo i) (hi i) := by
  have hex (i : Fin n) : ∃ z : StripZero, z.val.re = 1/2 ∧ z.val.im ∈ Set.Ioo (lo i) (hi i) :=
    exists_stripZero_of_signChange (lo := lo i) (hi := hi i) (hb i).2.1 (hsign i)
  let z (i : Fin n) : StripZero := (hex i).choose
  have hline (i : Fin n) := (hex i).choose_spec.1
  have hloc (i : Fin n) : (z i).val.im ∈ Set.Ioo (lo i) (hi i) := (hex i).choose_spec.2
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    exact Set.disjoint_left.mp (hdisj hij) (hloc i) (he ▸ hloc j)
  refine ⟨⟨z, hinj⟩, fun i ↦ ⟨mem_positiveStripWindow.mpr ?_, hline i, hloc i⟩⟩
  exact ⟨lt_of_le_of_lt (hb i).1 (hloc i).1, ((hloc i).2.trans_le (hb i).2.2).le⟩

/-- A bijection indexed by open brackets. Counting analytic order in the full strip detects
extra zeros anywhere in the positive window, including on its upper edge. -/
theorem catalog_of_signChanges {n : ℕ} {lo hi : Fin n → ℝ}
    (hb : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1127)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j))))
    (hsign : ∀ i, betaHardy (lo i) * betaHardy (hi i) < 0)
    (hcount : betaZeroCount 0 1127 = n) :
    ∃ e : Fin n ≃ ↥positiveStripWindow, ∀ i, (e i).val.val.re = 1/2 ∧
      (e i).val.val.im ∈ Set.Ioo (lo i) (hi i) ∧ zeroMultiplicity (e i).val = 1 := by
  classical
  obtain ⟨root, hroot⟩ := exists_isolates (lo := lo) (hi := hi) hb hdisj hsign
  let f (i : Fin n) : ↥positiveStripWindow := ⟨root i, (hroot i).1⟩
  have hinj : Function.Injective f := fun _ _ h ↦ root.injective (congrArg Subtype.val h)
  have hle : positiveStripWindow.card ≤ n := by
    rw [positiveStripWindow_eq, ← hcount]; exact card_stripZerosIn_le _ _
  have hcard : Fintype.card (Fin n) = Fintype.card ↥positiveStripWindow := by
    apply le_antisymm (Fintype.card_le_of_injective f hinj)
    simpa only [Fintype.card_coe, Fintype.card_fin] using hle
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  have hsum : ∑ _ ∈ positiveStripWindow, (1 : ℕ) = ∑ z ∈ positiveStripWindow, zeroMultiplicity z := by
    have htotal : ∑ z ∈ positiveStripWindow, zeroMultiplicity z = n := by rwa [positiveStripWindow_eq]
    simpa only [sum_const, smul_eq_mul, mul_one, htotal, Fintype.card_coe, Fintype.card_fin] using hcard.symm
  have hsimple := (sum_eq_sum_iff_of_le (fun z (_ : z ∈ positiveStripWindow) ↦ zeroMultiplicity_pos z)).mp hsum
  exact ⟨Equiv.ofBijective f hbij, fun i ↦ ⟨(hroot i).2.1, (hroot i).2.2, (hsimple _ (hroot i).1).symm⟩⟩

/-- The 1000 brackets used in the fine-sharpness computation. Every positive zero through
height 1127 occurs in its own open bracket and has analytic multiplicity one. -/
theorem catalog1000_of_signChanges {lo hi : Fin 1000 → ℝ}
    (hb : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1127)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j))))
    (hsign : ∀ i, betaHardy (lo i) * betaHardy (hi i) < 0)
    (hcount : betaZeroCount 0 1127 = 1000) :
    ∃ e : Fin 1000 ≃ ↥positiveStripWindow, ∀ i, (e i).val.val.re = 1/2 ∧
      (e i).val.val.im ∈ Set.Ioo (lo i) (hi i) ∧ zeroMultiplicity (e i).val = 1 :=
  catalog_of_signChanges (lo := lo) (hi := hi) hb hdisj hsign hcount

/-- Each bracket contains exactly one strip zero. Every positive strip zero in the closed
window is strictly below its top edge, lies on the critical line, and is simple. -/
theorem unique_in_brackets_and_simple {n : ℕ} {lo hi : Fin n → ℝ}
    (hb : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1127)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j))))
    (hsign : ∀ i, betaHardy (lo i) * betaHardy (hi i) < 0)
    (hcount : betaZeroCount 0 1127 = n) :
    (∀ i, ∃! z : StripZero, z.val.im ∈ Set.Ioo (lo i) (hi i)) ∧
      ∀ z : StripZero, 0 < z.val.im → z.val.im ≤ 1127 →
        z.val.re = 1/2 ∧ z.val.im < 1127 ∧ zeroMultiplicity z = 1 := by
  obtain ⟨e, he⟩ := catalog_of_signChanges (lo := lo) (hi := hi) hb hdisj hsign hcount
  constructor
  · intro i
    refine ⟨(e i).val, (he i).2.1, ?_⟩
    intro z hz
    have hmem := mem_positiveStripWindow.mpr
      ⟨lt_of_le_of_lt (hb i).1 hz.1, (hz.2.trans_le (hb i).2.2).le⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨z, hmem⟩
    have heq : (e j).val = z := congrArg Subtype.val hj
    have hloc := (he j).2.1
    rw [heq] at hloc
    have hji : j = i := by
      by_contra h
      exact Set.disjoint_left.mp (hdisj h) hloc hz
    subst j
    exact heq.symm
  · intro z hp hu
    obtain ⟨i, hi⟩ := e.surjective ⟨z, mem_positiveStripWindow.mpr ⟨hp, hu⟩⟩
    have h := he i
    rw [hi] at h
    exact ⟨h.1, h.2.1.2.trans_le (hb i).2.2, h.2.2⟩

/-- The `k`th rational endpoint of an interleaved table with common denominator `d`. -/
def scaledEndpoint (d : ℕ) (points : List ℕ) (k : ℕ) : ℝ := (points.getD k 0 : ℝ) / d

/-- An integer check of successive endpoints and the upper sentinel certifies the complete
real interval geometry. Row `i` uses positions `2*i` and `2*i+1`. -/
theorem scaledEndpoint_geometry {n d : ℕ} {points : List ℕ} (hd : 0 < d)
    (hlen : points.length = 2 * n)
    (hchain : List.IsChain (· < ·) (points ++ [1127 * d])) :
    (∀ i : Fin n, 0 ≤ scaledEndpoint d points (2 * i.val) ∧
      scaledEndpoint d points (2 * i.val) < scaledEndpoint d points (2 * i.val + 1) ∧
      scaledEndpoint d points (2 * i.val + 1) ≤ 1127) ∧
    Pairwise (fun i j : Fin n ↦ Disjoint
      (Set.Ioo (scaledEndpoint d points (2 * i.val)) (scaledEndpoint d points (2 * i.val + 1)))
      (Set.Ioo (scaledEndpoint d points (2 * j.val)) (scaledEndpoint d points (2 * j.val + 1)))) := by
  have hp := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hchain)
  have hD : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsize : (points ++ [1127 * d]).length = points.length + 1 := by simp
  have ordered {i j : ℕ} (hij : i < j) (hj : j < points.length) :
      scaledEndpoint d points i < scaledEndpoint d points j := by
    have hi := hij.trans hj
    have h := hp i j (by omega) (by omega) hij
    rw [List.getElem_append_left hi, List.getElem_append_left hj] at h
    rw [scaledEndpoint, scaledEndpoint, div_lt_div_iff_of_pos_right hD,
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact Nat.cast_lt.mpr h
  have below {i : ℕ} (hi : i < points.length) : scaledEndpoint d points i < 1127 := by
    have h := hp i points.length (by omega) (by omega) hi
    rw [List.getElem_append_left hi, List.getElem_concat_length rfl] at h
    rw [scaledEndpoint, List.getD_eq_getElem _ _ hi, div_lt_iff₀ hD]
    exact_mod_cast h
  constructor
  · intro i
    have hi := i.isLt
    refine ⟨?_, ordered (by omega) (by omega), (below (by omega)).le⟩
    exact div_nonneg (Nat.cast_nonneg _) hD.le
  · intro i j hne
    refine Set.disjoint_left.mpr fun t hit hjt ↦ ?_
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h := Fin.lt_def.mp hij
      have hj := j.isLt
      exact lt_asymm (hit.2.trans (ordered (by omega) (by omega))) hjt.1
    · have h := Fin.lt_def.mp hji
      have hi := i.isLt
      exact lt_asymm (hjt.2.trans (ordered (by omega) (by omega))) hit.1

/-- The certificate interface for 1000 rows from the two dyadic files. The integer length
and order checks are independent of the Hardy endpoint signs and the analytic zero count. -/
theorem catalog1000_of_scaledTable {d : ℕ} {points : List ℕ} (hd : 0 < d)
    (hlen : points.length = 2000)
    (hchain : List.IsChain (· < ·) (points ++ [1127 * d]))
    (hsign : ∀ i : Fin 1000, betaHardy (scaledEndpoint d points (2 * i.val)) *
      betaHardy (scaledEndpoint d points (2 * i.val + 1)) < 0)
    (hcount : betaZeroCount 0 1127 = 1000) :
    ∃ e : Fin 1000 ≃ ↥positiveStripWindow, ∀ i, (e i).val.val.re = 1/2 ∧
      (e i).val.val.im ∈ Set.Ioo (scaledEndpoint d points (2 * i.val))
        (scaledEndpoint d points (2 * i.val + 1)) ∧ zeroMultiplicity (e i).val = 1 := by
  obtain ⟨hb, hdisj⟩ := scaledEndpoint_geometry (n := 1000) hd hlen hchain
  exact catalog1000_of_signChanges hb hdisj hsign hcount

end Fujii.SharpnessZeroCatalog
