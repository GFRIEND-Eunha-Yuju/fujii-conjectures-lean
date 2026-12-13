import Fujii.SharpnessPairIntegers

/-! Restore the positive-base complex power removed by the Euler integral and
bound the quotient by the two checked Gamma columns. -/
noncomputable section
open Complex
namespace Fujii.SharpnessFine.PairBounds
set_option maxRecDepth 8192

/-- Removing the cutoff phase preserves the norm of the original pair. -/
def scaledPair (a v : ℝ) := pairGamma a v * phase (-(v/a * Real.log 64))

theorem norm_scaledPair (a v : ℝ) : ‖scaledPair a v‖ = ‖pairGamma a v‖ := by
  simp only [scaledPair, norm_mul, norm_phase, mul_one]

/-- The original phase gains `+(v/a)*log 64` when using the scaled numerator. -/
theorem product_scaledPair (a v x : ℝ) :
    pairGamma a v * phase x = scaledPair a v * phase (x + v/a * Real.log 64) := by
  rw [scaledPair, mul_assoc, ← phase_add, show -(v/a * Real.log 64) + (x + v/a * Real.log 64) = x by ring]

theorem scaledPair_mul_den {a : ℝ} (ha : 0 < a) (v : ℝ) :
    scaledPair a v * scaledGamma ((1/(2*a):ℝ):ℂ) = 4*scaledGamma (vertical (1/2) v / (a:ℂ)) := by
  let s : ℝ := 1/(2*a)
  let b : ℝ := v/a
  have hz : vertical (1/2) v / (a:ℂ) = (s:ℂ) + I*(b:ℂ) := by
    apply Complex.ext <;> simp [s,b,Complex.mul_re,Complex.mul_im]; ring
  have hbase : Complex.log (1/64 : ℂ) = -(Real.log 64:ℂ) := by
    rw [show (1/64:ℂ)=((1/64:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_log (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, ofReal_neg]
  have hp : (1/64:ℂ) ^ (vertical (1/2) v/(a:ℂ)) = (1/64:ℂ) ^ (s:ℂ) * phase (-(b*Real.log 64)) := by
    rw [hz, Complex.cpow_add _ _ (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num : (1/64:ℂ) ≠ 0) (I*(b:ℂ)), hbase]
    unfold phase; push_cast; congr 2; ring
  have hg : (Real.Gamma s:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by dsimp [s]; positivity)).ne'
  change (4 * Complex.Gamma _ / (Real.Gamma s:ℂ) * phase (-(b*Real.log 64))) *
    ((1/64:ℂ)^(s:ℂ) * Complex.Gamma (s:ℂ)) = 4*((1/64:ℂ)^_ * Complex.Gamma _)
  rw [hp, Complex.Gamma_ofReal]; field_simp

def atUnit (x : ℤ) : ℝ := (x:ℝ)/unit

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]
theorem fp_pos : 0 < (fp:ℝ) := by norm_num [fp]

theorem sample_ratio (q w : ℤ) : atUnit q / atUnit w = (q:ℝ)/w := by
  dsimp [atUnit]; field_simp [unit_pos.ne']

/-- Center for the scaled quotient, with the denominator from the real Gamma column. -/
def pairCenter (q w den : ℤ) : ℂ :=
  rect (4 * gammaRe realNum q w) (4 * gammaIm realNum q w) den

/-- A lower bound on the checked real column controls the division error in the pair. -/
theorem scaledPair_disk {q w den : ℤ} (hw : realNum ≤ w) (hd : fp ≤ den)
    (hden : gammaRe realNum 0 w = den ∧ gammaIm realNum 0 w = 0) :
    ‖scaledPair (atUnit w) (atUnit q) - pairCenter q w den‖ ≤ 16/10^21 := by
  have hr : 0 < realNum := by decide
  have hw' : 0 < w := hr.trans_le hw
  have hwR : (0:ℝ) < w := by exact_mod_cast hw'
  have hA : 0 < atUnit w := div_pos hwR unit_pos
  have hdR : (fp:ℝ) ≤ den := by exact_mod_cast hd
  have hd' : (0:ℝ) < den := fp_pos.trans_le hdR
  let C := scaledPair (atUnit w) (atUnit q)
  let B := pairCenter q w den
  let D := scaledGamma (rect realNum 0 w)
  let G := scaledGamma (rect realNum q w)
  let N := rect (gammaRe realNum q w) (gammaIm realNum q w) fp
  let d : ℝ := (den:ℝ)/fp
  have hC : ‖C‖ ≤ 4 := (norm_scaledPair ..).le.trans (norm_pairGamma_le_four hA _)
  have hz : vertical (1/2) (atUnit q) / ((atUnit w:ℝ):ℂ) = rect realNum q w := by
    apply Complex.ext
    · simp only [rect, div_ofReal_re, vertical_re, atUnit]; norm_num [realNum,unit]; ring
    · simp only [rect, div_ofReal_im, vertical_im, sample_ratio]
  have hs : ((1/(2*atUnit w):ℝ):ℂ) = rect realNum 0 w := by
    apply Complex.ext <;> simp [rect,atUnit,realNum,unit]
    ring
  have he : C*D = 4*G := by
    have h := scaledPair_mul_den hA (atUnit q); rwa [hz,hs] at h
  have en : ‖G-N‖ ≤ 2/10^21 := gamma_columns_disk hr hw' hw
  have ed : ‖(d:ℂ)-D‖ ≤ 2/10^21 := by
    have h := gamma_columns_disk (u:=0) hr hw' hw
    rw [hden.1,hden.2] at h
    have heq : rect den 0 fp = (d:ℂ) := by apply Complex.ext <;> simp [rect,d]
    rw [heq] at h; rwa [norm_sub_rev]
  have hBN : B*(d:ℂ) = 4*N := by
    apply Complex.ext <;>
      simp only [B,pairCenter,N,rect,d,mul_re,mul_im,ofReal_re,ofReal_im,Complex.re_ofNat,Complex.im_ofNat] <;>
      push_cast <;> field_simp [hd'.ne',fp_pos.ne'] <;> ring
  have hh : ‖(C-B)*(d:ℂ)‖ ≤ 16/10^21 := calc
    _ = ‖C*((d:ℂ)-D)+4*(G-N)‖ := by congr 1; linear_combination he - hBN
    _ ≤ ‖C‖*‖(d:ℂ)-D‖ + 4*‖G-N‖ := by simpa only [norm_mul, Complex.norm_ofNat] using norm_add_le (C*((d:ℂ)-D)) (4*(G-N))
    _ ≤ 4*(2/10^21) + 4*(2/10^21) := add_le_add (mul_le_mul hC ed (norm_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left en (by norm_num))
    _ = _ := by norm_num
  have hd1 : 1 ≤ d := (le_div_iff₀ fp_pos).mpr (by simpa using hdR)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hd1)] at hh
  exact (le_mul_of_one_le_right (norm_nonneg (C-B)) hd1).trans hh

end Fujii.SharpnessFine.PairBounds
