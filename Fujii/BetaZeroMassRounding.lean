import Fujii.LargeScaleArithmetic

/-! Strict rational certificates for the endpoint arithmetic in Section 2. -/
noncomputable section
open Real
namespace Fujii.BetaMassCalc

/-- Upper bound on the seven-term truncation after charging half of the first tail term. -/
theorem seven_terms_lt_pi_div_sixteen :
    log 3/3 - log 5/5 + log 7/7 - log 9/9 + log 11/11 - log 13/13 + log 15/15
      - (log 17/17)/2 < π/16 := by
  have h3 : log 3 < 1.09862 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  have h5 : 1.60943 < log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  have h7 : log 7 < 1.94592 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  have h9 : 2.19722 < log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  have h11 : log 11 < 2.39790 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  have h13 : 2.56494 < log 13 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  have h15 : log 15 < 2.70806 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  have h17 : 2.83321 < log 17 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval (native := false) [prec := 30]
  linarith only [h3,h5,h7,h9,h11,h13,h15,h17,Real.pi_gt_d2]

/-- The Gamma and conductor contribution gives a rational margin below `1/6`. -/
theorem archimedean_plus_half_lt :
    log (4/π) - eulerMascheroniConstant + 1/2 < 83/500 := by
  have he : 1.2735 < exp 0.242 := by dyadic_interval (native := false) [prec := 28]
  have hl : log (4/π) < 0.242 := by
    apply (Real.log_lt_iff_lt_exp (div_pos (by norm_num) Real.pi_pos)).mpr
    exact (show 4/π < 1.2735 by
      apply (div_lt_iff₀ Real.pi_pos).mpr
      linarith only [Real.pi_gt_d4]).trans he
  have hs : 3.14^2 < π^2 := by nlinarith only [Real.pi_gt_d2, sq_nonneg (π-3.14)]
  nlinarith only [hl,hs,Fujii.LargeScaleArithmetic.digamma_majorant_rounding]

end Fujii.BetaMassCalc
