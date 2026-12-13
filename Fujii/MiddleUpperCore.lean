import Fujii.SmoothingWeights
import Fujii.Deficit

/-! The upper finite-scale estimate, with the three integer count facts isolated. -/
noncomputable section
namespace Fujii
open FiniteRace

private theorem start_weight {a X : ℝ} (ha : 10 ≤ a) (hX : 600 ≤ X) :
    1/2 ≤ expWeight a X 463 := by
  have hp : 0 < X := by linarith
  have hsmall : (463:ℝ)/X ≤ 4/5 := (div_le_iff₀ hp).mpr (by linarith)
  have h : (463/X)^a ≤ (1/2:ℝ) := calc
    (463/X)^a ≤ (4/5:ℝ)^a := Real.rpow_le_rpow (by positivity) hsmall (by linarith)
    _ ≤ (4/5:ℝ)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ ≤ _ := by norm_num
  change 1/2 ≤ Real.exp (-((463:ℝ)/X)^a)
  linarith only [Real.add_one_le_exp (-((463/X)^a)),h]

private theorem tail_ratio : Real.exp (-(1/10:ℝ)) ≤ 10/11 := by
  rw [Real.exp_neg, ← one_div, show (10/11:ℝ) = 1/(1+1/10) by norm_num]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [Real.add_one_le_exp (1/10:ℝ)]

private theorem terminal_tail {a X : ℝ} (ha : 10 ≤ a) (hl : 600 ≤ X) (hr : X ≤ 1000000)
    (k : ℕ) : expWeight a X (k+3000001) ≤ expWeight a X 3000001 * (10/11:ℝ)^k := by
  have hX : 0 < X := by linarith
  have hbase : (3:ℝ) ≤ 3000001/X := (le_div_iff₀ hX).mpr (by linarith)
  have hpow : (59049:ℝ) ≤ (3000001/X)^a := calc
    _ = (3:ℝ)^(10:ℝ) := by norm_num
    _ ≤ (3:ℝ)^a := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hbase (by linarith)
  have hslope : (1/10:ℝ) * (3000001:ℕ) ≤ a * ((3000001:ℕ)/X)^a := by
    have hm := mul_le_mul ha hpow (by norm_num) (by linarith : 0 ≤ a)
    norm_num only [Nat.cast_ofNat]; linarith only [hm]
  exact (expWeight_tail_le (by linarith : 1 ≤ a) hX (N:=3000001) (by decide) hslope k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le tail_ratio k) (expWeight_pos ..).le)

private lemma upper_margin {s m w v : ℝ} (hs : s ≤ -(m+249*w)+w/(1-10/11))
    (hm : v-w-64*(45/(2*26833))-11612*(45/(2*616769)) ≤ m)
    (hv : 1/2 ≤ v) (hw : 0 ≤ w) : s < 0 := by
  rw [show w/(1-10/11) = 11*w by ring] at hs
  linarith only [hs,hm,hv,hw]

/-- Exact losses from the inclusive integer count imply negativity up to a million. -/
theorem expRace_of_finite_counts {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 600 ≤ X) (hr : X ≤ 1000000)
    (hsmall : ∀ n < 463, 0 ≤ delta n)
    (hreg : ∀ n, 463 ≤ n → n ≤ 3000000 → (n < 26833 ∨ 26927 ≤ n) →
      (n < 616769 ∨ 633883 ≤ n) → 1 ≤ delta n)
    (hfirst : debtBefore 26927 = debtBefore 26833 + 64)
    (hsecond : debtBefore 633883 = debtBefore 616769 + 11612)
    (hend : before 3000001 = 249) : expRace a X < 0 := by
  let w := expWeight a X
  have hX : 0 < X := by linarith
  have hp : 0 ≤ a := by linarith
  have hw : ∀ n, 0 ≤ binMass w n := expWeight_bin_nonneg hp hX
  have hbin (l : ℕ) (hl' : 0 < l) (n : ℕ) (hn : l ≤ n) : binMass w n ≤ 45/(2*l) := by
    have hlr : (0:ℝ) < l := by exact_mod_cast hl'
    have hnr : (l:ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ a/(2*n) := expWeight_bin_le hp hX n (lt_of_lt_of_le hl' hn)
      _ ≤ a/(2*l) := div_le_div_of_nonneg_left hp (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right ha' (by positivity)
  have h0 := mass_segment w (l:=0) (h:=463) (d:=0) (by decide) hw
    (fun n _ hn => by exact_mod_cast hsmall n hn)
  simp only [massBefore, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero] at h0
  have hstart : 0 ≤ massBefore w 463 := h0
  have hA := mass_segment w (l:=463) (h:=26833) (d:=1) (by decide) hw
    (fun n h hn => by exact_mod_cast hreg n h (by omega) (Or.inl hn) (Or.inl (by omega)))
  have hB := mass_segment_debt w (l:=26833) (h:=26927) (B:=45/(2*26833)) (by decide) hw
    (fun n hn _ => hbin 26833 (by decide) n hn)
  have hC := mass_segment w (l:=26927) (h:=616769) (d:=1) (by decide) hw
    (fun n h hn => by exact_mod_cast hreg n (by omega) (by omega) (Or.inr h) (Or.inl hn))
  have hD := mass_segment_debt w (l:=616769) (h:=633883) (B:=45/(2*616769)) (by decide) hw
    (fun n hn _ => hbin 616769 (by decide) n hn)
  have hE := mass_segment w (l:=633883) (h:=3000001) (d:=1) (by decide) hw
    (fun n h hn => by exact_mod_cast hreg n (by omega) (by omega) (Or.inr (by omega)) (Or.inr h))
  rw [hfirst, Nat.cast_add, add_sub_cancel_left] at hB
  rw [hsecond, Nat.cast_add, add_sub_cancel_left] at hD
  simp only [Nat.cast_ofNat] at hB hD
  have hm : w 463-w 3000001-64*(45/(2*26833))-11612*(45/(2*616769)) ≤ massBefore w 3000001 := by
    linarith only [hstart,hA,hB,hC,hD,hE]
  have hs := expRace_le_of_tail (by norm_num : (0:ℝ) ≤ 10/11) (by norm_num) (terminal_tail ha hl hr)
  rw [hend, Int.cast_ofNat] at hs
  exact upper_margin (m := massBefore w 3000001) (w := w 3000001) (v := w 463)
    hs hm (start_weight ha hl) (expWeight_pos ..).le

end Fujii
