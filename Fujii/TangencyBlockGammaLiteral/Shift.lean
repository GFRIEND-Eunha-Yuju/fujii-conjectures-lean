import Fujii.TangencyBlockGammaLiteral.Fixed

/-! Combine the principal logarithms in the finite Gamma shift, recording every quarter turn. -/

open Complex Finset
namespace Fujii.Tangency.BlockGamma.Literal

def factor (j k : ℕ) : ZC := (16*(3+k),j)
def clockwise (u : ZC) : ZC := (u.2,-u.1)

/-- Gaussian integer in the first quadrant and number of removed positive quarter turns. -/
def windingProduct (j : ℕ) : ℕ → ZC × ℕ
  | 0 => ((1,0),0)
  | k+1 => let (u,c) := windingProduct j k
           let v := times u (factor j k)
           if v.1 ≤ 0 then (clockwise v,c+1) else (v,c)

private theorem factor_sign (j k : ℕ) : 0 < (factor j k).1 ∧ 0 ≤ (factor j k).2 := by
  simp [factor]; omega

private theorem rotated_im_pos {u v : ZC} (hu : 0 < u.1) (hui : 0 ≤ u.2)
    (hv : 0 < v.1) (hvi : 0 ≤ v.2) (hr : (times u v).1 ≤ 0) : 0 < (times u v).2 := by
  change u.1*v.1-u.2*v.2 ≤ 0 at hr
  have h : 0 < v.2 := lt_of_le_of_ne hvi (by intro he; rw [← he,mul_zero,sub_zero] at hr; exact (mul_pos hu hv).not_ge hr)
  exact add_pos_of_pos_of_nonneg (mul_pos hu h) (mul_nonneg hui hv.le)

private theorem log_mul_right {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    log (u*v) = log u + log v := by
  apply Complex.log_mul (ne_zero_of_re_pos hu) (ne_zero_of_re_pos hv)
  obtain ⟨hl,hr⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  obtain ⟨hl',hr'⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  exact ⟨by linarith,by linarith⟩

private theorem undo_clockwise {v : ZC} (hp : 0 < v.2) :
    log (val v) = log (val (clockwise v)) + log I := by
  have he : val (clockwise v)*I = val v := by
    simp [val,clockwise]; linear_combination (-(v.1:ℂ)) * I_mul_I
  have hpos : 0 < (val (clockwise v)).re := by simp [clockwise]; exact hp
  rw [← he]; apply Complex.log_mul (ne_zero_of_re_pos hpos) I_ne_zero
  obtain ⟨hl,hr⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos))
  rw [arg_I]; exact ⟨by linarith [Real.pi_pos],by linarith⟩

theorem windingProduct_spec (j n : ℕ) :
    let (u,c) := windingProduct j n
    0 < u.1 ∧ 0 ≤ u.2 ∧ c ≤ n ∧
      ∑ k ∈ range n, log (val (factor j k)) = log (val u) + (c:ℂ)*log I := by
  induction n with
  | zero => simp [windingProduct,val]
  | succ n ih =>
    obtain ⟨hr,hi,hc,hs⟩ := ih
    let u := (windingProduct j n).1
    let c := (windingProduct j n).2
    let v := times u (factor j n)
    have hf := factor_sign j n
    have hlog : log (val v) = log (val u) + log (val (factor j n)) := by
      rw [show v = _ from rfl,val_times]; apply log_mul_right
      · rw [val_re]; exact_mod_cast hr
      · rw [val_re]; exact_mod_cast hf.1
    have hv : 0 ≤ v.2 := add_nonneg (mul_nonneg hr.le hf.2) (mul_nonneg hi hf.1.le)
    by_cases h : v.1 ≤ 0
    · have hp := rotated_im_pos hr hi hf.1 hf.2 h
      have hnext : windingProduct j (n+1) = (clockwise v,c+1) := ite_eq_left h
      simp only [hnext,neg_nonneg,sum_range_succ,Nat.cast_add,Nat.cast_one,clockwise,Nat.add_le_add_iff_right]
      refine ⟨hp,h,hc,?_⟩
      have hrot := undo_clockwise (v:=v) hp
      simp only [clockwise] at hrot
      linear_combination hs - hlog + hrot
    · have hnext : windingProduct j (n+1) = (v,c) := ite_eq_right h
      simp only [hnext,sum_range_succ]
      refine ⟨lt_of_not_ge h,hv,hc.trans (Nat.le_succ n),?_⟩
      linear_combination hs - hlog

/-- Scaling a nonzero Gaussian integer by a real power of two preserves its principal argument. -/
theorem log_split (u : ZC) (e : ℕ) (hu : val u ≠ 0) :
    log (val u) = log (atScale (2^e) u) + (e:ℂ)*(Real.log 2:ℂ) := by
  have hp : 0 < (2:ℝ)^e := by positivity
  have hne : atScale (2^e) u ≠ 0 := div_ne_zero hu (by norm_cast; positivity)
  have he : (((2:ℝ)^e:ℝ):ℂ) * atScale (2^e) u = val u := by simp [atScale]; field_simp
  conv_lhs => rw [← he,Complex.log_ofReal_mul hp hne,Real.log_pow]
  push_cast
  ring

/-- Exact branch formula for the shift in the interpolation reference. -/
theorem shift_sum_eq (j n e : ℕ) :
    let (u,c) := windingProduct j n
    ∑ k ∈ range n, log (vertical 3 ((j:ℝ)/16) + k) = log (atScale (2^e) u) +
      ((e:ℂ)-4*n)*(Real.log 2:ℂ) + (c:ℂ)*log I := by
  let u := (windingProduct j n).1
  let c := (windingProduct j n).2
  have h := windingProduct_spec j n
  have hu : val u ≠ 0 := ne_zero_of_re_pos (by rw [val_re]; exact_mod_cast h.1)
  have hs := log_split u e hu
  have hlog16 : (Real.log 16:ℂ) = 4*(Real.log 2:ℂ) := by
    rw [show (16:ℝ) = 2^(4:ℕ) by norm_num,Real.log_pow]; push_cast; ring
  have ht (k : ℕ) : log (val (factor j k)) = (Real.log 16:ℂ) + log (vertical 3 ((j:ℝ)/16)+k) := by
    have he : val (factor j k) = ((16:ℝ):ℂ) * (vertical 3 ((j:ℝ)/16)+k) := by
      simp [factor,val,vertical]; ring
    rw [he,Complex.log_ofReal_mul (by norm_num) (Complex.ne_zero_of_re_pos (by simp [vertical]; positivity))]
  have H := h.2.2.2
  simp only [ht,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hlog16] at H
  dsimp only
  linear_combination H + hs

end Fujii.Tangency.BlockGamma.Literal
