import Fujii.SharpnessBetaEulerEnclosure
import Fujii.SharpnessCountPositiveGrid

/-! Bounds for the entire upper half-edge of the zero-counting rectangle from
prefix sums on the single vertical line with real part `1/2`, at height `1127`. -/

noncomputable section
open Finset
open Fujii.SharpnessBetaEuler
namespace Fujii.SharpnessTopAbel

/-- Real part of an unweighted signed beta prefix at the critical-line endpoint. -/
def criticalPrefix (m : ℕ) : ℝ := (partialSum (vertical (1/2) 1127) m).re

private def topWeight (d : ℝ) (n : ℕ) : ℝ := (1 + 2 * (n : ℝ)) ^ (-d)

private theorem weight_nonneg (d : ℝ) (n : ℕ) : 0 ≤ topWeight d n :=
  Real.rpow_nonneg (by positivity) _

private theorem weight_antitone {d : ℝ} (hd : 0 ≤ d) : Antitone (topWeight d) := by
  intro n k h
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hd)
  have h' : (n:ℝ) ≤ k := by exact_mod_cast h
  linarith only [h']

private theorem weighted_term (d : ℝ) (n : ℕ) :
    (term (vertical (1/2+d) 1127) n).re = topWeight d n * (term (vertical (1/2) 1127) n).re := by
  let L := Real.log (1+2*(n:ℝ))
  have hs : vertical (1/2+d) 1127 = vertical (1/2) 1127 + (d:ℂ) := by
    simp only [vertical, Complex.ofReal_add]; ring
  have he : Complex.exp (-(d:ℂ)*(L:ℂ)) = (topWeight d n:ℂ) := by
    unfold topWeight
    rw [Real.rpow_def_of_pos (by positivity), Complex.ofReal_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, L]; rw [mul_comm]
  rw [term_eq_exp,term_eq_exp,hs]
  change ((-1:ℂ)^n * Complex.exp (-(vertical (1/2) 1127 + (d:ℂ))*(L:ℂ))).re = _
  rw [show -(vertical (1/2) 1127 + (d:ℂ))*(L:ℂ) = -(d:ℂ)*(L:ℂ) + -(vertical (1/2) 1127)*(L:ℂ) by ring,
    Complex.exp_add, he, mul_left_comm, Complex.re_ofReal_mul]

private theorem prefix_step (s : ℂ) (n : ℕ) :
    (partialSum s (n+1)).re = (partialSum s n).re + (term s n).re := by
  simp only [partialSum,sum_range_succ,Complex.add_re]

private theorem prefix_one (s : ℂ) : (partialSum s 1).re = 1 := by
  simp [partialSum,term]

/-- Abel summation with the first signed term kept exactly. -/
private theorem prefix_lower {d : ℝ} (hd : 0 ≤ d)
    (hfloor : ∀ m : ℕ, 1 ≤ m → m ≤ 1418 → -(1/8:ℝ) ≤ criticalPrefix m)
    (k : ℕ) (hk : k+1 ≤ 1418) :
    1 - (9/8:ℝ)*topWeight d 1 + (criticalPrefix (k+1) + 1/8)*topWeight d (k+1) ≤
      (partialSum (vertical (1/2+d) 1127) (k+1)).re := by
  induction k with
  | zero =>
    rw [Nat.zero_add,criticalPrefix,prefix_one,prefix_one]; linarith
  | succ k ih =>
    have prev := ih (by omega)
    have floor := hfloor (k+1+1) (by omega) hk
    have mono := weight_antitone hd (show k+1 ≤ k+1+1 by omega)
    have prod := mul_nonneg (show 0 ≤ criticalPrefix (k+1+1) + 1/8 by linarith only [floor]) (sub_nonneg.mpr mono)
    have step : criticalPrefix (k+1+1) = criticalPrefix (k+1) + (term (vertical (1/2) 1127) (k+1)).re := prefix_step _ _
    rw [prefix_step,weighted_term,step]
    rw [step] at prod
    linarith only [prev,prod]

private theorem neg_recip_pow {b : ℝ} (hb : 0 ≤ b) {k : ℕ} (hk : k ≠ 0) :
    (b ^ (-(1/(k:ℝ))) : ℝ)^k = b⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [show -(1/(k:ℝ))*(k:ℝ) = -1 by field_simp, Real.rpow_neg_one]

private theorem weight_one_hi {d : ℝ} (hd : 0 ≤ d) : topWeight d 1 ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hd)

private theorem weight_one_cut {d : ℝ} {k : ℕ} {a : ℝ} (hk : k ≠ 0) (ha : 0 ≤ a)
    (hd : 1/(k:ℝ) ≤ d) (hpow : (3:ℝ)⁻¹ ≤ a^k) : topWeight d 1 ≤ a := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3:ℝ)) (neg_le_neg hd)
  have t : (3:ℝ)^(-(1/(k:ℝ))) ≤ a := le_of_pow_le_pow_left₀ hk ha ((neg_recip_pow (by norm_num : 0 ≤ (3:ℝ)) hk).trans_le hpow)
  norm_num [topWeight]
  exact h.trans t

private theorem weight_last_cut {d : ℝ} {k : ℕ} {a : ℝ} (hk : k ≠ 0)
    (hd : d ≤ 1/(k:ℝ)) (hpow : a^k ≤ (2837:ℝ)⁻¹) : a ≤ topWeight d 1418 := by
  have t : a ≤ (2837:ℝ)^(-(1/(k:ℝ))) :=
    le_of_pow_le_pow_left₀ hk (Real.rpow_nonneg (by norm_num) _) (hpow.trans_eq (neg_recip_pow (by norm_num) hk).symm)
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2837:ℝ)) (neg_le_neg hd)
  norm_num [topWeight]
  exact t.trans h

private theorem weight_margin {d : ℝ} (hd : 0 ≤ d) :
    (1/64:ℝ) ≤ 1 - (9/8:ℝ)*topWeight d 1 + (13/40:ℝ)*topWeight d 1418 := by
  rcases le_total d (1/16) with h | h
  · have u := weight_one_hi hd
    have l := weight_last_cut (k := 16) (a := 1/2) (by decide) (by exact h) (by norm_num)
    linarith only [u,l]
  · rcases le_total d (1/8) with h' | h'
    · have u := weight_one_cut (k := 16) (a := 15/16) (by decide) (by norm_num) h (by norm_num)
      have l := weight_last_cut (k := 8) (a := 1/4) (by decide) h' (by norm_num)
      linarith only [u,l]
    · have u := weight_one_cut (k := 8) (a := 7/8) (by decide) (by norm_num) h' (by norm_num)
      linarith only [u,weight_nonneg d 1418]

/-- Transfer two prefix minima to every horizontal ordinate of the half-edge. -/
theorem alignedPrefix_lower {d : ℝ} (hd : 0 ≤ d)
    (hfloor : ∀ m : ℕ, 1 ≤ m → m ≤ 1418 → -(1/8:ℝ) ≤ criticalPrefix m)
    (hlate : ∀ m : ℕ, 1274 ≤ m → m ≤ 1418 → (1/5:ℝ) ≤ criticalPrefix m)
    {m : ℕ} (hm : 1274 ≤ m) (hm' : m ≤ 1418) :
    (1/64:ℝ) ≤ (partialSum (vertical (1/2+d) 1127) m).re := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hl := prefix_lower hd hfloor k hm'
  have hA : (13/40:ℝ) ≤ criticalPrefix (k+1)+1/8 := by linarith only [hlate _ hm hm']
  have hc := mul_le_mul hA (weight_antitone hd hm') (weight_nonneg d 1418) (by linarith only [hA])
  linarith only [weight_margin hd,hc,hl]

private def partialFlat (s : ℂ) (M J k : ℕ) : ℂ := partialSum s M +
  ∑ i ∈ range k, (tailWeight J i : ℂ)*term s (M+i)

private theorem partialFlat_step (s : ℂ) (M J k : ℕ) :
    (partialFlat s M J (k+1)).re = (partialFlat s M J k).re + tailWeight J k * (term s (M+k)).re := by
  rw [partialFlat, partialFlat, sum_range_succ, ← add_assoc, Complex.add_re,Complex.re_ofReal_mul]

private theorem tailWeight_mono {J k : ℕ} (hk : k < J) : tailWeight J (k+1) ≤ tailWeight J k := by
  unfold tailWeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show tailNumerator J (k+1) ≤ tailNumerator J k by rw [tailNumerator_step hk]; omega)

/-- The Euler tail weights preserve any common lower bound on real parts of prefixes. -/
theorem flatApprox_re_lower {s : ℂ} {M J : ℕ} {B : ℝ}
    (h : ∀ k ≤ J, B ≤ (partialSum s (M+k)).re) : B ≤ (flatApprox s M J).re := by
  have go (k : ℕ) (hk : k ≤ J) :
      B + ((partialSum s (M+k)).re - B)*tailWeight J k ≤ (partialFlat s M J k).re := by
    induction k with
    | zero =>
      have hp := h 0 (Nat.zero_le _)
      have hw := tailWeight_mem J 0
      simpa [partialFlat] using (show B + ((partialSum s (M+0)).re-B)*tailWeight J 0 ≤ (partialSum s (M+0)).re by
        linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hw.2)])
    | succ k ih =>
      have prev := ih (by omega)
      have hn := h (k+1) hk
      have mono := tailWeight_mono (show k < J by omega)
      have step : (partialSum s (M+(k+1))).re = (partialSum s (M+k)).re + (term s (M+k)).re := by
        rw [← Nat.add_assoc,prefix_step]
      have hw := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr mono)
      rw [step] at hw ⊢
      rw [partialFlat_step]
      linarith only [prev,hw]
  have hj := go J le_rfl
  have hz : tailWeight J J = 0 := by simp [tailWeight]
  rw [hz,mul_zero,add_zero] at hj
  exact hj

set_option maxRecDepth 5000 in
/-- A single verified table on the critical line gives strict positivity on the whole edge. -/
theorem positive_edge_of_prefixes
    (hfloor : ∀ m : ℕ, 1 ≤ m → m ≤ 1418 → -(1/8:ℝ) ≤ criticalPrefix m)
    (hlate : ∀ m : ℕ, 1274 ≤ m → m ≤ 1418 → (1/5:ℝ) ≤ criticalPrefix m) :
    ∀ x ∈ Set.Icc (1/2:ℝ) 2, 0 < (SharpnessZeroCount.betaTop x).re := by
  intro x hx
  let s := vertical x 1127
  have hflat : (1/64:ℝ) ≤ (flatApprox s 1274 144).re := by
    apply flatApprox_re_lower
    intro k hk
    have heq : 1/2 + (x-1/2) = x := by ring
    simpa only [s,heq] using (alignedPrefix_lower (d:=x-1/2) (sub_nonneg.mpr hx.1) hfloor hlate (m:=1274+k) (by omega) (by omega))
  have err := norm_sub_flatApprox_top (s:=s) (by simpa [s] using hx.1) (by simpa [s] using hx.2) (by simp [s])
  have reErr := (Complex.abs_re_le_norm _).trans err
  rw [Complex.sub_re,abs_le] at reErr
  change 0 < (chi4.LFunction s).re
  have small : radius 141 < 1/64 := by norm_num [radius]
  linarith only [hflat,reErr.1,small]

end Fujii.SharpnessTopAbel
