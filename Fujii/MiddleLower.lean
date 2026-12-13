import Fujii.SmoothingWeights
import Fujii.CountBoundsSmall

/-! Strict negativity from the certified bin [3,5) for 29 ≤ X ≤ 600. -/
noncomputable section
namespace Fujii
open FiniteRace

private lemma exp_neg_one_le_half : Real.exp (-1:ℝ) ≤ 1/2 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Real.add_one_le_exp (1:ℝ)]

private theorem bin_three_to_five {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 29 ≤ X) (hh : X ≤ 600) :
    (1/5:ℝ)*(1/120:ℝ)^45 ≤ expWeight a X 3 - expWeight a X 5 := by
  have hX : 0 < X := by linarith
  have hpos : 0 < 5/X := by positivity
  have hx : 5/X ≤ 1/2 := (div_le_iff₀ hX).mpr (by linarith)
  have hy : (1:ℝ)/120 ≤ 5/X := (le_div_iff₀ hX).mpr (by linarith)
  have hlow : (1/120:ℝ)^45 ≤ (5/X)^a := by
    calc
      _ = (1/120:ℝ)^(45:ℝ) := by norm_num
      _ ≤ (1/120:ℝ)^a := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha'
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hy (by linarith)
  have hupper : (5/X)^a ≤ 1/2 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hpos (by linarith : 5/X ≤ 1) (by linarith : 1 ≤ a)
    simpa only [Real.rpow_one] using h.trans (by simpa only [Real.rpow_one] using hx)
  have hw5 : 1/2 ≤ expWeight a X 5 := by
    change 1/2 ≤ Real.exp (-((5:ℝ)/X)^a)
    linarith [Real.add_one_le_exp (-((5/X)^a))]
  have h35 : (3/5:ℝ)^a ≤ 3/5 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (3/5:ℝ))
      (by norm_num) (by linarith : 1 ≤ a)
  have hg : (2/5:ℝ) * (1/120:ℝ)^45 ≤ (5/X)^a - (3/X)^a := by
    have hfactor : 3/X = (3/5:ℝ)*(5/X) := by ring
    rw [hfactor, Real.mul_rpow (by norm_num) hpos.le]
    linarith only [hlow, mul_le_mul_of_nonneg_right h35 (Real.rpow_nonneg hpos.le a)]
  have hmul : expWeight a X 3 = expWeight a X 5 * Real.exp ((5/X)^a - (3/X)^a) := by
    unfold expWeight expKernel; norm_num only [Nat.cast_ofNat]; rw [← Real.exp_add]; congr 1; ring
  have he : (2/5:ℝ) * (1/120:ℝ)^45 ≤ Real.exp ((5/X)^a-(3/X)^a) - 1 := by
    linarith [Real.add_one_le_exp ((5/X)^a-(3/X)^a)]
  have hm := mul_le_mul hw5 he (by positivity) (expWeight_pos a X 5).le
  rw [hmul]
  linarith only [hm]

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private lemma middle_lower_margin {s m w u v : ℝ} (hs : s ≤ -(m+w)+w/(1-1/2))
    (hw : w ≤ u) (hu : u < v) (hv : v ≤ m) : s < 0 := by
  have heq : w / (1-1/2:ℝ) = 2*w := by ring
  rw [heq] at hs
  linarith only [hs,hw,hu,hv]

/-- The lower middle-scale portion of the critical-exponent proof, uniform in the exponent. -/
theorem expRace_middle_lower {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 29 ≤ X) (hh : X ≤ 600) : expRace a X < 0 := by
  let w := expWeight a X
  have hX : 0 < X := by linarith
  have hw := expWeight_bin_nonneg (by linarith : 0 ≤ a) hX
  have h3 := mass_segment w (l:=0) (h:=3) (d:=0) (by decide) hw
    (fun n _ hn => by exact_mod_cast delta_nonneg_to_first (show n < 26861 by omega))
  have h5 := mass_segment w (l:=3) (h:=5) (d:=1) (by decide) hw
    (fun n hl hn => by exact_mod_cast delta_three_five hl hn)
  have hend := mass_segment w (l:=5) (h:=26833) (d:=0) (by decide) hw
    (fun n _ hn => by exact_mod_cast delta_nonneg_to_first (show n < 26861 by omega))
  simp only [massBefore, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero] at h3
  have h0 : 0 ≤ massBefore w 3 := h3
  have harea : (1/5:ℝ)*(1/120:ℝ)^45 ≤ massBefore w 26833 := by
    have hdiff : (1/5:ℝ)*(1/120:ℝ)^45 ≤ w 3-w 5 := bin_three_to_five ha ha' hl hh
    linarith only [h0,h5,hend,hdiff]
  have hbase : (40:ℝ) ≤ 26833/X := (le_div_iff₀ hX).mpr (by linarith)
  have hpow : (40:ℝ)^(10:ℕ) ≤ (26833/X)^a := by
    calc
      _ = (40:ℝ)^(10:ℝ) := by norm_num
      _ ≤ (40:ℝ)^a := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hbase (by linarith)
  have ht (k : ℕ) : w (k+26833) ≤ w 26833 * (1/2:ℝ)^k := by
    have hslope : (1:ℝ) * (26833:ℕ) ≤ a * ((26833:ℕ)/X)^a := by
      norm_num only [Nat.cast_ofNat, one_mul]
      nlinarith only [hpow,ha,mul_nonneg (sub_nonneg.mpr ha) (Real.rpow_nonneg (by positivity : 0 ≤ 26833/X) a)]
    exact (expWeight_tail_le (by linarith : 1 ≤ a) hX (N:=26833) (by decide) hslope k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half k) (expWeight_pos ..).le)
  have htail : w 26833 ≤ (1/2:ℝ)^512 := by
    change Real.exp (-((26833:ℝ)/X)^a) ≤ _
    calc
      _ ≤ Real.exp (512 * (-1:ℝ)) := Real.exp_le_exp.mpr (by norm_num at hpow; linarith)
      _ = Real.exp (-1:ℝ)^(512:ℕ) := by exact Real.exp_nat_mul (-1) 512
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half _
  have hs := expRace_le_of_tail (by norm_num : (0:ℝ)≤1/2) (by norm_num) ht
  change expRace a X ≤ -(massBefore w 26833 + (before 26833:ℝ)*w 26833) + w 26833/(1-1/2) at hs
  rw [before_26833] at hs
  have hgap : (1/2:ℝ)^512 < (1/5:ℝ)*(1/120:ℝ)^45 := by norm_num
  simp only [Int.cast_one, one_mul] at hs
  exact middle_lower_margin (m := massBefore w 26833) (w := w 26833)
    (u := (1/2:ℝ)^512) (v := (1/5:ℝ)*(1/120:ℝ)^45) hs htail hgap harea

end Fujii
