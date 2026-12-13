import Fujii.SharpnessHardySignsEval
import Fujii.SharpnessHardySignsTerms

/-! Certified error budgets at the two bracket precisions. -/

open Complex
open Fujii.SharpnessBetaEuler
namespace Fujii.SharpnessHardySigns

noncomputable def eps (n : ℕ) : ℝ := 1/2^n
private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem eps_le_one (n : ℕ) : eps n ≤ 1 := by
  unfold eps; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

noncomputable def cost (B : ℝ) (bits k n : ℕ) : ℝ :=
  3^k*(2*(B/2^k)^n + n*(4/2^bits) + 2/2^bits)

structure Good (c : Params) : Prop where
  logSmall : (16:ℝ)/2^c.logSquares ≤ 1/2
  logCost : cost 16 c.bits c.logSquares c.logTerms ≤ eps c.logExpBits
  logBudget : 16384*eps c.logExpBits + (2:ℝ)^c.logSlack/2^c.bits ≤ eps c.logBits/2
  powSmall : (16384:ℝ)/2^c.powerSquares ≤ 1/2
  powCost : cost 16384 c.bits c.powerSquares c.powerTerms ≤ eps c.powerBits
  combined : 2*(1128*eps c.logBits) + eps c.powerBits ≤ eps c.termBits

set_option exponentiation.threshold 8192 in
theorem low_good : Good low := by constructor <;> norm_num [low,cost,eps]

set_option exponentiation.threshold 8192 in
theorem high_good : Good high := by constructor <;> norm_num [high,cost,eps]

@[simp] theorem cast_scale (c : Params) : (c.scale:ℝ) = 2^c.bits := by simp [Params.scale]
theorem scale_pos (c : Params) : 0 < c.scale := by unfold Params.scale; positivity

/-- The component and total error statements apply at any accepted dyadic argument. -/
theorem checked_term (c : Params) (H : Good c) {n : ℕ} {v : Node}
    (hc : nodeCheck c n v = true) {p d : ℤ} (hd : 0 < d) (ht : |(p:ℝ)/d| ≤ 1127) :
    ‖term (vertical (1/2) ((p:ℝ)/d)) n - point (signedAt c p d n v) c.scale‖ ≤ eps c.termBits := by
  simp only [nodeCheck, decide_eq_true_eq] at hc
  obtain ⟨hq,hqmax,hbmax,hcheck,_⟩ := hc
  let b : ℤ := 1+2*n
  have hb : 0 < b := by dsimp [b]; positivity
  have hs := scale_pos c
  have hs' : (0:ℝ) < c.scale := by exact_mod_cast hs
  let u : ℝ := (v.q:ℝ)/c.scale
  have hu : 0 ≤ u := div_nonneg (by exact_mod_cast hq) hs'.le
  have hu' : u ≤ 12 := (div_le_iff₀ hs').mpr (by exact_mod_cast hqmax)
  have hz : point (-v.q,0) c.scale = ((-u:ℝ):ℂ) := by
    apply Complex.ext
    · change ((-v.q:ℤ):ℝ)/(c.scale:ℝ) = -((v.q:ℝ)/c.scale)
      rw [Int.cast_neg, neg_div]
    · change ((0:ℤ):ℝ)/(c.scale:ℝ) = 0
      simp
  have hExp := integerExp_error (-v.q,0) (d:=c.scale) (S:=c.scale) hs hs c.logSquares c.logTerms
    (T:=16) (by rw [hz,norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg hu]; linarith only [hu'])
    (by rw [hz,ofReal_re]; exact neg_nonpos.mpr hu) H.logSmall
    (by simpa only [cost, cast_scale] using H.logCost) (eps_le_one _)
  have hbmax' : b ≤ 16384 := hbmax
  have hbmaxR : (b:ℝ) ≤ 16384 := by exact_mod_cast hbmax'
  have hbudget : (b:ℝ)*eps c.logExpBits + (((2:ℤ)^c.logSlack:ℤ):ℝ)/c.scale ≤ eps c.logBits/2 := by
    apply (add_le_add (mul_le_mul_of_nonneg_right hbmaxR (eps_pos _).le) le_rfl).trans
    simpa only [Int.cast_pow,Int.cast_ofNat,cast_scale] using H.logBudget
  have hlog := log_of_exp_check hb hs hExp hcheck hbudget (by linarith only [eps_le_one c.logBits])
  rw [show 2*(eps c.logBits/2) = eps c.logBits by ring] at hlog
  simp only [b,Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat] at hlog
  let s := vertical (1/2) ((p:ℝ)/d)
  have sn : ‖s‖ ≤ 1128 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [s,vertical_re,vertical_im, abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2)]
    linarith only [ht]
  have harg := point_powerArg v.q p hd hs
  have hp := integerExp_error (powerArg v.q p d) (d:=2*d*c.scale) (S:=c.scale)
    (by positivity) hs c.powerSquares c.powerTerms (T:=16384)
    (by rw [harg,norm_mul,norm_neg,norm_real,Real.norm_eq_abs,abs_of_nonneg hu];
        exact (mul_le_mul sn hu' hu (by norm_num)).trans (by norm_num))
    (by rw [harg]; simp only [mul_re,neg_re,vertical_re,ofReal_re,ofReal_im,mul_zero,sub_zero];
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu)
    H.powSmall (by simpa only [cost, cast_scale] using H.powCost) (eps_le_one _)
  have hsmall := mul_le_mul_of_nonneg_right sn (eps_pos c.logBits).le
  have htot := H.combined
  have h := term_error n hd hs hq (s:=s) rfl hlog
    (hsmall.trans (by linarith only [htot, eps_le_one c.termBits, (eps_pos c.powerBits).le])) _ hp
  have hsign : signedAt c p d n v = signed n (powerAt c p d v.q) := by
    simp only [signedAt, signed, scaleGaussian, neg_one_pow_eq_ite, Nat.even_iff]
  rw [hsign]
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hsmall (by norm_num)) le_rfl).trans htot)

end Fujii.SharpnessHardySigns
