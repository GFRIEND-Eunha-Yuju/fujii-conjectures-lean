import Fujii.SharpnessZeroCatalog
import Vendor.GoldbachLean.LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles

/-! The positive-height argument principle for the entire conductor-four completion. -/
noncomputable section
open Complex Set Filter GBLinnikMajorAnalyticCompletedZeros.Primitive
open scoped Topology
namespace Fujii.SharpnessZeroCount

abbrev completionSlope := logDeriv betaCompletion

lemma completion_analytic (s : ℂ) : AnalyticAt ℂ betaCompletion s :=
  (completion_differentiable chi4 chi4_ne_one).analyticAt s

lemma slope_analytic {s : ℂ} (hs : betaCompletion s ≠ 0) : AnalyticAt ℂ completionSlope s :=
  (completion_analytic s).deriv.div (completion_analytic s) hs

private lemma slope_meromorphic (s : ℂ) : MeromorphicAt completionSlope s :=
  (completion_analytic s).deriv.meromorphicAt.div (completion_analytic s).meromorphicAt

/-- Multiplication by the local parameter recovers the analytic order of the *uncompleted* beta. -/
theorem completion_pole_limit (ρ : StripZero) :
    Tendsto (fun z : ℂ ↦ (z - ρ.val) * completionSlope z) (𝓝[≠] ρ.val) (𝓝 (zeroMultiplicity ρ : ℂ)) := by
  have hfinite : analyticOrderAt betaCompletion ρ.val ≠ ⊤ := by
    rw [completion_orderAt chi4 chi4_ne_one ρ.property.1]; exact beta_order_finite _
  obtain ⟨g, hg, hn, he⟩ := (completion_analytic _).analyticOrderAt_ne_top.mp hfinite
  rw [completion_orderNatAt chi4 chi4_ne_one ρ.property.1] at he
  change betaCompletion =ᶠ[𝓝 ρ.val] (fun z : ℂ ↦ (z - ρ.val) ^ zeroMultiplicity ρ * g z) at he
  have hc : ContinuousAt (fun z : ℂ ↦ (zeroMultiplicity ρ : ℂ) + (z-ρ.val) * logDeriv g z) ρ.val :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul (hg.deriv.div hg hn).continuousAt)
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] ρ.val ≤ 𝓝 ρ.val)
  simp only [sub_self, zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [(logDeriv_congr_nhds he).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h hgz hg0 hz
  have hz0 : z - ρ.val ≠ 0 := sub_ne_zero.mpr hz
  have hd : HasDerivAt (fun w : ℂ ↦ w - ρ.val) 1 z := (hasDerivAt_id z).sub_const ρ.val
  change _ = (z-ρ.val) * logDeriv betaCompletion z
  rw [h, logDeriv_fun_mul (f := fun w : ℂ ↦ (w-ρ.val)^zeroMultiplicity ρ) (g := g) z (pow_ne_zero _ hz0) hg0 (hd.differentiableAt.pow _) hgz.differentiableAt,
    logDeriv_fun_pow hd.differentiableAt, logDeriv_apply (fun w : ℂ ↦ w - ρ.val), hd.deriv]
  field_simp [hz0]

/-- The simple logarithmic pole has the strip zero's genuine multiplicity as its residue. -/
theorem completion_residue (ρ : StripZero) : residue completionSlope ρ.val = (zeroMultiplicity ρ : ℂ) :=
  residue_eq_of_tendsto (completion_pole_limit ρ)

private lemma slope_simple (s : ℂ) : (-1 : ℤ) ≤ meromorphicOrderAt completionSlope s := by
  by_cases hs : betaCompletion s = 0
  · obtain ⟨ρ, rfl⟩ := (betaCompletion_zero_iff s).mp hs
    have hm := slope_meromorphic ρ.val
    have hsub : MeromorphicAt (fun w : ℂ ↦ w-ρ.val) ρ.val := (analyticAt_id.sub analyticAt_const).meromorphicAt
    have h := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hsub.mul hm)).mp ⟨_, completion_pole_limit ρ⟩
    rw [meromorphicOrderAt_mul hsub hm, meromorphicOrderAt_id_sub_const] at h
    cases he : meromorphicOrderAt completionSlope ρ.val with
    | top => exact le_top
    | coe k =>
      rw [he, ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
      exact WithTop.coe_le_coe.mpr (by omega)
  · exact (WithTop.coe_le_coe.mpr (by decide : (-1:ℤ) ≤ 0)).trans (slope_analytic hs).meromorphicOrderAt_nonneg

/-- The positive, counterclockwise rectangle has width three. Every zero at the bottom is
excluded analytically. The top condition is the only avoidance premise. -/
theorem rectangle_count {T : ℝ} (hT : 0 ≤ T) (htop : ∀ ρ : StripZero, ρ.val.im ≠ T) :
    RectangleIntegral' completionSlope (vertical (-1) 0) (vertical 2 T) = (betaZeroCount 0 T : ℂ) := by
  classical
  let R := Rectangle (vertical (-1) 0) (vertical 2 T)
  let P : Set ℂ := {s | meromorphicOrderAt completionSlope s < 0}
  let K := (stripZerosIn 0 T).map (Function.Embedding.subtype _)
  have memR {s : ℂ} : s ∈ R ↔ s.re ∈ Icc (-1:ℝ) 2 ∧ s.im ∈ Icc 0 T := by
    simp only [R, Rectangle, vertical_re, vertical_im, uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2),
      uIcc_of_le hT, mem_reProdIm]
  have zero_of_pole {s : ℂ} (hs : s ∈ P) : ∃ ρ : StripZero, s = ρ.val := by
    apply (betaCompletion_zero_iff s).mp
    by_contra hn
    exact (show meromorphicOrderAt completionSlope s < 0 from hs).not_ge (slope_analytic hn).meromorphicOrderAt_nonneg
  have inside {s : ℂ} (hs : s ∈ K) : s ∈ R := by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hs
    change ρ.val ∈ R
    exact memR.mpr ⟨⟨by linarith [ρ.property.1], by linarith [ρ.property.2.1]⟩, mem_stripZerosIn.mp hρ⟩
  have hsub : R ∩ P ⊆ (K : Set ℂ) := by
    intro s hs
    obtain ⟨ρ,rfl⟩ := zero_of_pole hs.2
    exact Finset.mem_map.mpr ⟨ρ, mem_stripZerosIn.mpr (memR.mp hs.1).2, rfl⟩
  have border : Disjoint (RectangleBorder (vertical (-1) 0) (vertical 2 T)) P := by
    apply Set.disjoint_left.mpr
    intro s hs hp
    obtain ⟨ρ,rfl⟩ := zero_of_pole hp
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, vertical_im, vertical_re] at hs
    rcases hs with ((hb | hl) | ht) | hr
    · exact stripZero_im_ne_zero ρ hb.2
    · linarith [hl.1, ρ.property.1]
    · exact htop ρ ht.2
    · linarith [hr.1, ρ.property.2.1]
  have hset : R ∩ P = (K : Set ℂ) ∩ P := Set.Subset.antisymm
    (fun _ hs ↦ ⟨hsub hs,hs.2⟩) (fun _ hs ↦ ⟨inside hs.1,hs.2⟩)
  have he := RectangleIntegral'_eq_sumResiduesIn (f := completionSlope)
    (z := vertical (-1) 0) (w := vertical 2 T) (by norm_num) (by simpa using hT)
    (fun s _ ↦ slope_meromorphic s) border (K.finite_toSet.subset hsub) (fun s _ ↦ slope_simple s)
  have extend := sumResiduesIn_inter_eq_of_set_eq (F := completionSlope) hset (fun s _ hp ↦
    residue_eq_zero_of_not_pole_of_meromorphicAt (slope_meromorphic s) (le_of_not_gt hp))
  rw [he, extend, sumResiduesIn, Finset.tsum_subtype', Finset.sum_map, betaZeroCount, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun ρ _ ↦ completion_residue ρ)

end Fujii.SharpnessZeroCount
