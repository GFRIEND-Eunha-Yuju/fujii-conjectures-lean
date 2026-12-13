import Fujii.TangencyBlockGamma
import Fujii.DigammaDifference

/-! Bounds on the imaginary part of the normalized log Gamma. Horizontal recurrence
controls the discrepancy from `z log z - z`. The digamma difference series controls
its value after a large positive shift, using a telescoping reciprocal majorant. -/
noncomputable section
open Complex Set Finset Filter
open scoped Topology
namespace Fujii.SharpnessZeroCount

/-- Main term with derivative the principal logarithm on the right half-plane. -/
def gammaPrimitive (z : ℂ) := z * Complex.log z - z

/-- Imaginary part of the difference, with the log Gamma branch fixed at 1. -/
def phaseError (z : ℂ) := (logGamma z - gammaPrimitive z).im

private theorem primitive_deriv {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt gammaPrimitive (Complex.log z) z := by
  have h := ((hasDerivAt_id z).mul (Complex.hasDerivAt_log (Or.inl hz))).sub (hasDerivAt_id z)
  change HasDerivAt (id * Complex.log - id) (Complex.log z) z
  simpa only [id_eq, one_mul, mul_inv_cancel₀ (Complex.ne_zero_of_re_pos hz),
    add_sub_cancel_right] using h

private theorem horizontal_im_deriv {f : ℂ → ℂ} {d : ℂ} {x t : ℝ}
    (h : HasDerivAt f d (vertical x t)) :
    HasDerivAt (fun y : ℝ ↦ (f (vertical y t)).im) d.im x := by
  have g := (hasDerivAt_id' (x : ℂ)).add_const ((t:ℂ)*I)
  have hc := (h.comp (x : ℂ) (h := fun w : ℂ ↦ w + (t : ℂ)*I) g).comp_ofReal
  simpa only [vertical, Function.comp_def, Complex.imCLM_apply, mul_one] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hc

private theorem vertical_im_deriv {f : ℂ → ℂ} {d : ℂ} {x t : ℝ}
    (h : HasDerivAt f d (vertical x t)) :
    HasDerivAt (fun y : ℝ ↦ (f (vertical x y)).im) d.re t := by
  have g := ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add (x:ℂ)
  have hc := (h.comp (t : ℂ) (h := fun w : ℂ ↦ (x : ℂ) + w*I) g).comp_ofReal
  simpa only [vertical, Function.comp_def, Complex.imCLM_apply, one_mul, Complex.mul_I_im] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc

/-- The difference between two digammas beyond `N` is bounded by a telescoping series. -/
theorem digamma_shift_bound {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : (N:ℝ) ≤ w.re) :
    ‖digamma w - digamma ((N:ℂ)+1)‖ ≤ ‖w - ((N:ℂ)+1)‖ / N := by
  let s := (N:ℂ) + 1
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : 0 < s.re := by simp only [s, add_re, natCast_re, one_re]; positivity
  have hw' := hn.trans_le hw
  have series := (hasSum_digamma_sub hs hw').tendsto_sum_nat.norm
  apply le_of_tendsto' series
  intro n
  let a (k : ℕ) := ((N:ℝ) + k)⁻¹
  have term (k : ℕ) : ‖(s+k)⁻¹ - (w+k)⁻¹‖ ≤ ‖w-s‖ * (a k - a (k+1)) := by
    have hk : 0 < (N:ℝ) + k := by positivity
    have hwk : (N:ℝ) + k ≤ ‖w+k‖ := (by linarith only [hw] : (N:ℝ)+k ≤ w.re+k).trans (by simpa using re_le_norm (w+k))
    have hsk : (N:ℝ) + k + 1 ≤ ‖s+k‖ := by simpa [s, add_right_comm] using re_le_norm (s+k)
    have hs0 : s+k ≠ 0 := norm_pos_iff.mp ((by linarith only [hk] : 0 < (N:ℝ)+k+1).trans_le hsk)
    have hw0 : w+k ≠ 0 := norm_pos_iff.mp (hk.trans_le hwk)
    have ident : (s+k)⁻¹ - (w+k)⁻¹ = (w-s) / ((s+k)*(w+k)) := by field_simp; ring
    have adiff : a k - a (k+1) = ((N:ℝ)+k+1)⁻¹ * ((N:ℝ)+k)⁻¹ := by
      dsimp [a]; push_cast; rw [← add_assoc]; field_simp; ring
    rw [ident, norm_div, norm_mul, adiff, ← mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (mul_pos (by linarith only [hk]) hk)
      (mul_le_mul hsk hwk hk.le (norm_nonneg _))
  calc
    ‖∑ k ∈ range n, ((s+k)⁻¹ - (w+k)⁻¹)‖ ≤ ∑ k ∈ range n, ‖(s+k)⁻¹ - (w+k)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range n, ‖w-s‖ * (a k - a (k+1)) := sum_le_sum (fun k _ ↦ term k)
    _ = ‖w-s‖ * (a 0 - a n) := by rw [← Finset.mul_sum, sum_range_sub']
    _ ≤ ‖w-s‖ / N := by
      rw [div_eq_mul_inv]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [a, Nat.cast_zero, add_zero, sub_le_self_iff]; positivity

private theorem log_gap {b a : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    Real.log a - Real.log b ≤ (a-b)/b := by
  rw [← Real.log_div (hb.trans_le hab).ne' hb.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos (hb.trans_le hab) hb)).trans_eq (by field_simp)

private theorem shifted_slope_bound {N : ℕ} (hN : 0 < N) {x t u : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hut : u ≤ t) :
    |(digamma (vertical (x+N) u) - Complex.log (vertical (x+N) u)).re| ≤ 2*(t+1)/N := by
  let w := vertical (x+N) u
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hw : (N:ℝ) ≤ w.re := by rw [show w.re = x+N from vertical_re ..]; linarith only [hx]
  have hbase : (digamma ((N:ℂ)+1)).re = (harmonic N:ℝ) - Real.eulerMascheroniConstant := by
    simp only [digamma_nat_add_one, sub_re, ofReal_re, ratCast_re]
  have hlow : Real.log (N:ℝ) ≤ (digamma ((N:ℂ)+1)).re := by
    rw [hbase]; have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
    simp only [Real.eulerMascheroniSeq', ite_eq_right hN.ne'] at h; linarith only [h]
  have hhigh : (digamma ((N:ℂ)+1)).re ≤ Real.log ((N:ℝ)+1) := by
    rw [hbase]; have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
    dsimp only [Real.eulerMascheroniSeq] at h; linarith only [h]
  have hdist : ‖w - ((N:ℂ)+1)‖ ≤ t+1 := by
    have he : w - ((N:ℂ)+1) = ((x-1:ℝ):ℂ) + (u:ℂ)*I := by dsimp [w,vertical]; push_cast; ring
    rw [he]; apply (norm_add_le ..).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx'), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, norm_I, mul_one]; linarith only [hut, hx]
  have hnorm : ‖w‖ ≤ (N:ℝ)+(t+1) := by
    have hs : 0 ≤ x + N := by positivity
    apply (norm_add_le ((x+N:ℝ):ℂ) ((u:ℂ)*I)).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hu, norm_I, mul_one]; linarith only [hut,hx']
  have hloNorm := hw.trans (re_le_norm w)
  have hg : |(digamma w - digamma ((N:ℂ)+1)).re| ≤ (t+1)/N :=
    ((abs_re_le_norm _).trans (digamma_shift_bound hN hw)).trans (div_le_div_of_nonneg_right hdist hn.le)
  have hloglo : Real.log (N:ℝ) ≤ Real.log ‖w‖ := Real.log_le_log hn hloNorm
  have hloghi : Real.log ‖w‖ - Real.log (N:ℝ) ≤ (t+1)/N :=
    (log_gap hn hloNorm).trans (div_le_div_of_nonneg_right (by linarith only [hnorm]) hn.le)
  have hone : Real.log ((N:ℝ)+1) - Real.log (N:ℝ) ≤ (t+1)/N :=
    (log_gap hn (by linarith)).trans (div_le_div_of_nonneg_right (by linarith only [hu,hut]) hn.le)
  change |(digamma w - Complex.log w).re| ≤ _
  rw [sub_re, log_re, abs_le]; rw [sub_re, abs_le] at hg
  rw [mul_div_assoc]
  constructor <;> linarith only [hg.1, hg.2, hlow, hhigh, hloglo, hloghi, hone]

/-- At abscissa `x+N`, integrating the real part of digamma minus log gives a
uniform bound which tends to zero as `N` tends to infinity. -/
theorem phaseError_shift_le {N : ℕ} (hN : 0 < N) {x t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1) (ht : 0 ≤ t) :
    |phaseError (vertical (x+N) t)| ≤ (2*(t+1)/N)*t := by
  let f (u : ℝ) := phaseError (vertical (x+N) u)
  let d (u : ℝ) := (digamma (vertical (x+N) u) - Complex.log (vertical (x+N) u)).re
  have hxN : 0 < x+N := by positivity
  have der (u : ℝ) : HasDerivAt f (d u) u := by
    have hp : 0 < (vertical (x+N) u).re := by simpa only [vertical_re] using hxN
    exact vertical_im_deriv ((hasDerivAt_logGamma_digamma hp).sub (primitive_deriv hp))
  have h0 : f 0 = 0 := by
    simp only [f,phaseError,vertical,gammaPrimitive, Complex.ofReal_zero,zero_mul,add_zero,
      logGamma_real hxN, ← Complex.ofReal_log hxN.le, sub_im,ofReal_im,mul_im,zero_mul,mul_zero,
      add_zero,sub_zero]
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (f' := d) (C := 2*(t+1)/N) (a := 0) (b := t)
    (fun u _ ↦ (der u).hasDerivWithinAt)
    (fun u hu ↦ by simpa only [Real.norm_eq_abs,d] using shifted_slope_bound hN hx hx' hu.1 hu.2.le) t ⟨ht,le_rfl⟩
  simpa only [h0,sub_zero,Real.norm_eq_abs] using H

private theorem arg_antitone {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun x : ℝ ↦ (vertical x t).arg) (Ioi 0) := by
  have der {x : ℝ} (hx : 0 < x) : HasDerivAt (fun y : ℝ ↦ (vertical y t).arg)
      ((vertical x t)⁻¹).im x := by
    simpa only [Complex.log_im] using horizontal_im_deriv
      (Complex.hasDerivAt_log (z := vertical x t) (Or.inl (by simpa only [vertical_re] using hx)))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ ((vertical x t)⁻¹).im) (convex_Ioi _)
    (fun x hx ↦ (der hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (der (interior_subset hx)).hasDerivWithinAt)
  intro x _
  simp only [inv_im, vertical_im]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (inv_nonneg.mpr (normSq_nonneg _))

private theorem error_step {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    phaseError (vertical x t) ≤ phaseError (vertical (x+1) t) ∧
    phaseError (vertical (x+1) t) + (vertical (x+1) t).arg ≤ phaseError (vertical x t) + (vertical x t).arg := by
  let f (u : ℝ) := (gammaPrimitive (vertical u t)).im
  have der {u : ℝ} (hu : 0 < u) : HasDerivAt f (vertical u t).arg u := by
    simpa only [f, Complex.log_im] using horizontal_im_deriv
      (primitive_deriv (z := vertical u t) (by simpa only [vertical_re] using hu))
  have hlt : x < x+1 := by linarith
  obtain ⟨c,hc,hs⟩ := exists_hasDerivAt_eq_slope f (fun u ↦ (vertical u t).arg) hlt
    (fun u hu ↦ (der (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ der (hx.trans hu.1))
  have lo := arg_antitone ht (hx.trans hc.1) (hx.trans hlt) hc.2.le
  have hi := arg_antitone ht hx (hx.trans hc.1) hc.1.le
  have eqv : vertical (x+1) t = vertical x t + 1 := by dsimp only [vertical]; push_cast; ring
  have recurrence := congrArg Complex.im (Tangency.BlockGamma.logGamma_add_one (z := vertical x t)
    (show 0 < (vertical x t).re by simpa only [vertical_re] using hx))
  rw [← eqv, add_im, log_im] at recurrence
  simp only [f,add_sub_cancel_left,div_one] at hs
  simp only [phaseError,sub_im]; constructor <;> linarith only [hs,lo,hi,recurrence]

/-- A one-radian-scale Stirling enclosure for the imaginary part of the chosen
branch. Its width is precisely the polar angle at `x+it`. -/
theorem phaseError_mem {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (ht : 0 ≤ t) :
    -(vertical x t).arg ≤ phaseError (vertical x t) ∧ phaseError (vertical x t) ≤ 0 := by
  have shift (N : ℕ) : phaseError (vertical x t) ≤ phaseError (vertical (x+N) t) ∧
      phaseError (vertical (x+N) t) + (vertical (x+N) t).arg ≤ phaseError (vertical x t) + (vertical x t).arg := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      obtain ⟨h1,h2⟩ := error_step (x := x+n) (by positivity) ht
      exact ⟨ih.1.trans h1, h2.trans ih.2⟩
  have limit : Tendsto (fun n : ℕ ↦ phaseError (vertical (x+n) t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ ↦ 2*(t+1)/(n:ℝ)*t)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simpa only [Real.norm_eq_abs] using phaseError_shift_le hn hx hx' ht
    · simpa only [zero_mul] using ((tendsto_const_div_atTop_nhds_zero_nat (2*(t+1))).mul_const t)
  have lower : 0 ≤ phaseError (vertical x t) + (vertical x t).arg := by
    apply le_of_tendsto' limit
    intro n
    have ha : 0 ≤ (vertical (x+n) t).arg := Complex.arg_nonneg_iff.mpr (by simpa only [vertical_im] using ht)
    exact (le_add_of_nonneg_right ha).trans (shift n).2
  exact ⟨by linarith only [lower], ge_of_tendsto' limit (fun n ↦ (shift n).1)⟩

end Fujii.SharpnessZeroCount
