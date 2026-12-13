import Fujii.SharpnessFine

/-! # Conjugate pairs in the finite sharpness certificate

The closed window contains both members of each conjugate pair. On the critical line
we use the positive member, retain its analytic multiplicity, and evaluate every phase
at the same real log-scale. The final theorem exposes the root inventory and the two
finite numerical comparisons required for the sharpness interval.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Fujii.SharpnessFine

/-- Critical-line representatives in the height window with strictly positive ordinate. -/
def positiveWindow : Finset StripZero :=
  window.filter fun z ↦ z.val.re = 1 / 2 ∧ 0 < z.val.im

theorem mem_positiveWindow (hRH : RH4) {z : StripZero} :
    z ∈ positiveWindow ↔ z ∈ window ∧ 0 < z.val.im := by
  simp [positiveWindow, re_stripZero hRH]

private lemma reflected_mem_window {z : StripZero} :
    reflectedBetaZero z ∈ window ↔ z ∈ window := by
  simp only [window, mem_stripZerosIn, Set.mem_Icc, reflectedBetaZero_val, Complex.conj_im]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

/-- The analytic beta function has no real strip zero, so the zero endpoint adds no row. -/
theorem positiveWindow_eq_stripZerosIn (hRH : RH4) : positiveWindow = stripZerosIn 0 1127 := by
  ext z
  rw [mem_positiveWindow hRH, window, mem_stripZerosIn, mem_stripZerosIn]
  change ((-1127 ≤ z.val.im ∧ z.val.im ≤ 1127) ∧ 0 < z.val.im) ↔
    0 ≤ z.val.im ∧ z.val.im ≤ 1127
  constructor
  · exact fun ⟨⟨_, hu⟩, hl⟩ ↦ ⟨hl.le, hu⟩
  · rintro ⟨hl, hu⟩
    exact ⟨⟨by linarith, hu⟩, lt_of_le_of_ne hl (Ne.symm (stripZero_im_ne_zero z))⟩

/-- Reindex the full finite sum using the actual involution on zeros of the beta function. -/
theorem sum_window_pairs (hRH : RH4) {M : Type*} [AddCommMonoid M] (f : StripZero → M) :
    ∑ z ∈ window, f z = ∑ z ∈ positiveWindow, (f z + f (reflectedBetaZero z)) := by
  classical
  let e : StripZero ↪ StripZero := ⟨reflectedBetaZero, reflectedBetaZero_involutive.injective⟩
  have hmap (z : StripZero) : z ∈ positiveWindow.map e ↔ z ∈ window ∧ z.val.im < 0 := by
    have hiff : z ∈ positiveWindow.map e ↔ reflectedBetaZero z ∈ positiveWindow := by
      constructor
      · intro hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        simpa only [e, Function.Embedding.coeFn_mk, reflectedBetaZero_involutive w] using hw
      · intro hz
        exact Finset.mem_map.mpr ⟨_, hz, reflectedBetaZero_involutive z⟩
    rw [hiff, mem_positiveWindow hRH, reflected_mem_window, reflectedBetaZero_val, Complex.conj_im]
    simp
  have hunion : window = positiveWindow ∪ positiveWindow.map e := by
    ext z
    rw [Finset.mem_union, mem_positiveWindow hRH, hmap]
    constructor
    · intro hz
      rcases lt_or_gt_of_ne (stripZero_im_ne_zero z) with h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, h⟩
    · exact fun h ↦ h.elim And.left And.left
  have hdisj : Disjoint positiveWindow (positiveWindow.map e) := by
    apply Finset.disjoint_left.mpr
    intro z hp hn
    exact (not_lt.mpr ((mem_positiveWindow hRH).mp hp).2.le) ((hmap z).mp hn).2
  rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_add_distrib]
  rfl

/-- Unsigned complex coefficient of one conjugate pair of multiplicity one. -/
def pairGamma (a t : ℝ) : ℂ :=
  4 * Complex.Gamma (vertical (1 / 2) t / (a : ℂ)) / (Real.Gamma (1 / (2 * a)) : ℂ)

/-- Under `RH4` the numerator evaluates Gamma at the actual zero divided by `a`. -/
theorem pairGamma_at_stripZero (hRH : RH4) (a : ℝ) (z : StripZero) :
    pairGamma a z.val.im = 4 * Complex.Gamma (z.val / (a : ℂ)) /
      (Real.Gamma (1 / (2 * a)) : ℂ) := by
  have hz : vertical (1 / 2) z.val.im = z.val :=
    Complex.ext (by rw [vertical_re, re_stripZero hRH]) (vertical_im _ _)
  rw [pairGamma, hz]

private lemma pairGamma_neg (a t : ℝ) : pairGamma a (-t) = conj (pairGamma a t) := by
  have hv : vertical (1 / 2) (-t) = conj (vertical (1 / 2) t) := by
    apply Complex.ext <;> simp only [vertical_re, vertical_im, Complex.conj_re, Complex.conj_im]
  have hd : vertical (1 / 2) (-t) / (a : ℂ) = conj (vertical (1 / 2) t / (a : ℂ)) := by
    rw [hv, map_div₀, Complex.conj_ofReal]
  unfold pairGamma
  rw [hd, Complex.Gamma_conj, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]

/-- Each single-zero coefficient carries half the pair factor and the Fourier minus sign. -/
theorem coefficient_eq_neg_half_pair {a : ℝ} (ha : 0 < a) (z : StripZero) :
    normalizedPhaseCoefficients a 1 z = -((zeroMultiplicity z : ℂ) * pairGamma a z.val.im / 2) := by
  rw [coefficient_one_eq_gamma ha, pairGamma, show (1 / 2 : ℝ) / a = 1 / (2 * a) by ring]
  ring

private lemma coefficient_reflected {a : ℝ} (ha : 0 < a) (z : StripZero) :
    normalizedPhaseCoefficients a 1 (reflectedBetaZero z) = conj (normalizedPhaseCoefficients a 1 z) := by
  simp only [coefficient_eq_neg_half_pair ha, zeroMultiplicity_reflected, reflectedBetaZero_val,
    Complex.conj_im, pairGamma_neg, map_neg, map_div₀, map_mul, map_natCast, map_ofNat]

/-- The finite absolute comparison sums one norm per pair, with analytic multiplicity. -/
theorem windowAbsolute_eq_positive (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    windowAbsolute a = ∑ z ∈ positiveWindow, (zeroMultiplicity z : ℝ) * ‖pairGamma a z.val.im‖ := by
  rw [windowAbsolute, sum_window_pairs hRH]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [coefficient_reflected ha, Complex.norm_conj, coefficient_eq_neg_half_pair ha]
  simp only [norm_neg, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  ring

/-- The same reindexing works on the common orbit closure, whose coordinates conjugate in pairs. -/
theorem windowPhase_group_eq_positive (hRH : RH4) {a : ℝ} (ha : 0 < a) (u : BetaPhaseGroup) :
    windowPhase a u.val = ∑ z ∈ positiveWindow,
      (zeroMultiplicity z : ℝ) * (-(pairGamma a z.val.im * (u.val z : ℂ)).re) := by
  rw [windowPhase, Complex.re_sum, sum_window_pairs hRH]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have href : normalizedPhaseCoefficients a 1 (reflectedBetaZero z) * (u.val (reflectedBetaZero z) : ℂ) =
      conj (normalizedPhaseCoefficients a 1 z * (u.val z : ℂ)) := by
    rw [coefficient_reflected ha, phase_reflected, Circle.coe_inv_eq_conj, map_mul]
  have hsum : normalizedPhaseCoefficients a 1 z * (u.val z : ℂ) +
      normalizedPhaseCoefficients a 1 z * (u.val z : ℂ) =
      -((zeroMultiplicity z : ℂ) * (pairGamma a z.val.im * (u.val z : ℂ))) := by
    rw [coefficient_eq_neg_half_pair ha]
    ring
  rw [href, Complex.conj_re, ← Complex.add_re, hsum, Complex.neg_re]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_neg]

/-- Signed contribution for one positive ordinate at log-scale `y` in the Arb certificate. -/
def signedGammaPair (a y t : ℝ) : ℝ :=
  -(pairGamma a t * Complex.exp (Complex.I * ((t * y : ℝ) : ℂ))).re

/-- All positive ordinates use the same `y`, including its sign. -/
theorem windowPhase_orbit_eq_positive (hRH : RH4) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    windowPhase a (betaPhaseOrbit y) = ∑ z ∈ positiveWindow,
      (zeroMultiplicity z : ℝ) * signedGammaPair a y z.val.im := by
  simpa only [betaPhaseOrbit, Circle.coe_exp, signedGammaPair, mul_comm Complex.I] using
    windowPhase_group_eq_positive hRH ha ⟨betaPhaseOrbit y, betaPhaseOrbit_mem_group y⟩

private lemma neg_norm_le_signedGammaPair (a y t : ℝ) : -‖pairGamma a t‖ ≤ signedGammaPair a y t := by
  unfold signedGammaPair
  rw [mul_comm Complex.I, ← Circle.coe_exp]
  apply neg_le_neg
  simpa only [norm_mul, Circle.norm_coe, mul_one] using
    Complex.re_le_norm (pairGamma a t * (Circle.exp (t * y) : ℂ))

/-- Distinct isolates exhaust the positive window and are simple when their number equals the
argument-principle count *with multiplicity*. Positivity of each analytic order is essential. -/
theorem isolates_cover_and_simple (hRH : RH4) {n : ℕ} (root : Fin n ↪ StripZero)
    (hmem : ∀ i, root i ∈ positiveWindow) (hcount : betaZeroCount 0 1127 = n) :
    Finset.univ.map root = positiveWindow ∧ ∀ z ∈ positiveWindow, zeroMultiplicity z = 1 := by
  classical
  have htotal : ∑ z ∈ positiveWindow, zeroMultiplicity z = n := by
    rwa [positiveWindow_eq_stripZerosIn hRH]
  have hle (z : StripZero) (_ : z ∈ positiveWindow) : 1 ≤ zeroMultiplicity z := zeroMultiplicity_pos z
  have hcard : positiveWindow.card ≤ n := calc
    positiveWindow.card = ∑ _ ∈ positiveWindow, (1 : ℕ) := by simp
    _ ≤ ∑ z ∈ positiveWindow, zeroMultiplicity z := Finset.sum_le_sum hle
    _ = n := htotal
  have hsub : Finset.univ.map root ⊆ positiveWindow := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact hmem i
  have hcover := Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)
  have hone : ∑ _ ∈ positiveWindow, (1 : ℕ) = ∑ z ∈ positiveWindow, zeroMultiplicity z := by
    rw [htotal, ← hcover]
    simp
  exact ⟨hcover, fun z hz ↦ ((Finset.sum_eq_sum_iff_of_le hle).mp hone z hz).symm⟩

/-- Use the first `k` indexed isolates with their signs and subtract the remaining norms.
The count and the injective inventory justify unit weights in both finite checks. -/
theorem window_bounds_of_isolates (hRH : RH4) {n : ℕ} (root : Fin n ↪ StripZero)
    (hmem : ∀ i, root i ∈ positiveWindow) (hcount : betaZeroCount 0 1127 = n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) (k : ℕ) :
    windowAbsolute a = ∑ i : Fin n, ‖pairGamma a (root i).val.im‖ ∧
    (∑ i : Fin n with i.val < k, signedGammaPair b y (root i).val.im) -
      (∑ i : Fin n with k ≤ i.val, ‖pairGamma b (root i).val.im‖) ≤ windowPhase b (betaPhaseOrbit y) := by
  classical
  obtain ⟨hcover, hsimple⟩ := isolates_cover_and_simple hRH root hmem hcount
  have hsum (f : ℝ → ℝ) : (∑ z ∈ positiveWindow, (zeroMultiplicity z : ℝ) * f z.val.im) =
      ∑ i : Fin n, f (root i).val.im := by
    rw [← hcover, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hsimple _ (hmem i)]
  rw [windowAbsolute_eq_positive hRH ha, windowPhase_orbit_eq_positive hRH hb,
    hsum (fun t ↦ ‖pairGamma a t‖), hsum (signedGammaPair b y)]
  refine ⟨rfl, ?_⟩
  let p (i : Fin n) : Prop := i.val < k
  let s (i : Fin n) := signedGammaPair b y (root i).val.im
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ p s
  simp only [p, not_lt] at hsplit
  rw [← hsplit, sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  have hrest : (∑ i : Fin n with k ≤ i.val, -‖pairGamma b (root i).val.im‖) ≤
      ∑ i : Fin n with k ≤ i.val, s i :=
    Finset.sum_le_sum fun i _ ↦ neg_norm_le_signedGammaPair b y (root i).val.im
  rw [Finset.sum_neg_distrib] at hrest
  exact hrest

set_option maxRecDepth 8192 in
/-- The literal sharpness interval follows from the indexed comparisons at the certificate's
one integer witness. The root inventory, multiplicity count, and Arb inequalities are inputs. -/
theorem alphaStar_interval_of_isolate_checks (hRH : RH4) (root : Fin 1000 ↪ StripZero)
    (hmem : ∀ i, root i ∈ positiveWindow) (hcount : betaZeroCount 0 1127 = 1000)
    (hlo : (∑ i : Fin 1000, ‖pairGamma 20.404423534 (root i).val.im‖) < 1 - 4 / 10^11)
    (hhi : 1 + 1 / 10^8 <
      (∑ i : Fin 1000 with i.val < 162, signedGammaPair 20.404424091 (witness : ℝ) (root i).val.im) -
      (∑ i : Fin 1000 with 162 ≤ i.val, ‖pairGamma 20.404424091 (root i).val.im‖)) :
    20.404423534 < alphaStar ∧ alphaStar < 20.404424091 := by
  obtain ⟨heq, hle⟩ := window_bounds_of_isolates hRH root hmem hcount
    (by norm_num : (0 : ℝ) < 20.404423534) (by norm_num : (0 : ℝ) < 20.404424091) (witness : ℝ) 162
  apply alphaStar_interval_of_finite_checks hRH
  · rw [heq]
    exact hlo
  · exact lt_of_lt_of_le hhi hle

end Fujii.SharpnessFine
