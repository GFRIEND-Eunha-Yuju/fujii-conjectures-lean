import Fujii.FifthOrderDrift
import Fujii.FifthOrderLaplace
import Fujii.FifthOrderWeight

/-! Factorization of the project's fractional Mellin symbol on `re s = 3`. -/
noncomputable section
open Set MeasureTheory Complex
namespace Fujii.FifthOrder

private lemma density_difference (u : ℝ) : levyDensity 1 3 u / 5 - levyDensity 5 5 u = tilted u := by
  have he : Real.exp (-5*u) = Real.exp (-3*u) * Real.exp (-2*u) := by rw [← Real.exp_add]; congr 1; ring
  simp only [levyDensity, tilted, jump, neg_one_mul, he, div_eq_mul_inv, mul_inv_rev]; ring

private lemma damping_phase (g u : ℝ) : damping g u =
    Complex.exp (-((g:ℂ)*I)*u) * (Real.exp (-3*u) : ℝ) := by
  rw [damping, ofReal_exp, ← Complex.exp_add]; congr 1
  simp only [vertical, ofReal_mul, ofReal_neg, ofReal_ofNat]; ring

private lemma compensated_eq (g : ℝ) :
    (∫ u in Ioi (0:ℝ), levyIntegrand 1 3 g u)/5 - (∫ u in Ioi (0:ℝ), levyIntegrand 5 5 g u) =
    laplace g jump - (mass:ℂ) + (g:ℂ)*I*((Real.log 5-3/2)/5:ℝ) := by
  have hpoint (u : ℝ) : levyIntegrand 1 3 g u / 5 - levyIntegrand 5 5 g u =
      damped g jump u - (tilted u : ℂ) + (g:ℂ)*I*((u*tilted u:ℝ):ℂ) := by
    have h : (levyDensity 1 3 u : ℂ)/5 - levyDensity 5 5 u = tilted u := by exact_mod_cast density_difference u
    calc _ = levyPhase g u * (tilted u : ℂ) := by rw [← h]; unfold levyIntegrand; ring
         _ = _ := by simp only [levyPhase, damped, damping_phase, tilted, ofReal_mul]; ring
  have hA := (integrableOn_levyIntegrand one_pos (by norm_num : (0:ℝ)<3) g).div_const (5:ℂ)
  have hB := integrableOn_levyIntegrand (by norm_num : (0:ℝ)<5) (by norm_num : (0:ℝ)<5) g
  have hC : IntegrableOn (fun u => damped g jump u - (tilted u:ℂ)) (Ioi 0) :=
    (integrable_damped_jump g).sub integrable_tilted.ofReal
  have hD := first_tilted_moment.1.ofReal.const_mul ((g:ℂ)*I)
  have hmass : (∫ u in Ioi (0:ℝ), (tilted u:ℂ)) = (mass:ℂ) := integral_ofReal
  have hmoment : (∫ u in Ioi (0:ℝ), ((u*tilted u:ℝ):ℂ)) = (((Real.log 5-3/2)/5:ℝ):ℂ) :=
    (integral_ofReal (μ:=volume.restrict (Ioi 0)) (f:=fun u : ℝ => u*tilted u)).trans (congrArg Complex.ofReal first_tilted_moment.2)
  have hsub : (∫ u in Ioi (0:ℝ), damped g jump u - (tilted u:ℂ)) = laplace g jump - mass := calc
    _ = laplace g jump - (∫ u in Ioi (0:ℝ), (tilted u:ℂ)) := integral_sub (integrable_damped_jump g) integrable_tilted.ofReal
    _ = _ := by rw [hmass]
  calc _ = ∫ u in Ioi (0:ℝ), levyIntegrand 1 3 g u/5 - levyIntegrand 5 5 g u := by
           rw [integral_sub hA hB, integral_div]
       _ = ∫ u in Ioi (0:ℝ), (damped g jump u - (tilted u:ℂ)) + (g:ℂ)*I*((u*tilted u:ℝ):ℂ) :=
           setIntegral_congr_fun measurableSet_Ioi fun u _ => hpoint u
       _ = (∫ u in Ioi (0:ℝ), damped g jump u - (tilted u:ℂ)) +
           ∫ u in Ioi (0:ℝ), (g:ℂ)*I*((u*tilted u:ℝ):ℂ) := integral_add hC hD
       _ = _ := by
           rw [hsub, integral_const_mul, hmoment]

private lemma digamma_gap : Complex.digamma 3 - Complex.digamma 1 = 3/2 := by
  have hn (n : ℕ) (hn : 0 < n) (m : ℕ) : (n:ℂ) ≠ -(m:ℂ) := by
    intro h; have H := congrArg Complex.re h; simp at H
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h1 := digamma_apply_add_one 1 (by exact_mod_cast hn 1 (by decide))
  have h2 := digamma_apply_add_one 2 (by exact_mod_cast hn 2 (by decide))
  norm_num at h1 h2; linear_combination h2 + h1

private lemma log_symbol (g : ℝ) : logGamma (vertical 3 g) / 5 =
    ((Real.log 2:ℝ):ℂ)/5 - mass + (g:ℂ)*I*Real.log 5/5 + logGamma (vertical 5 g/5) + laplace g jump := by
  have h3 := logGamma_sub_eq_levyIntegral (a:=1) (c:=3) one_pos (by norm_num) g
  have h5 := logGamma_sub_eq_levyIntegral (a:=5) (c:=5) (by norm_num) (by norm_num) g
  have hr3 : Real.Gamma 3 = 2 := by simpa using Real.Gamma_nat_eq_factorial 2
  have hl3 : logGamma 3 = ((Real.log 2:ℝ):ℂ) := by
    simpa only [ofReal_ofNat, hr3] using logGamma_real (x:=3) (by norm_num)
  have hl1 : logGamma 1 = 0 := by simpa using logGamma_real (x:=1) one_pos
  norm_num only [ofReal_one, ofReal_ofNat, div_one, div_self (by norm_num : (5:ℂ) ≠ 0), hl1, hl3, sub_zero] at h3 h5
  have hc := compensated_eq g
  push_cast at hc
  unfold vertical; push_cast
  linear_combination h3/5 - h5 + hc + (g:ℂ)*I/5 * digamma_gap

/-- The order-one-fifth symbol factors into the quintic weight and the positive jump series. -/
theorem symbol_factorization (g : ℝ) : mellinSymbol 1 (1/5) (vertical 3 g) =
    (scale : ℂ) * weightSymbol g * (1 + laplace g jumpSeries) := by
  rw [laplace_series, mellinSymbol, weightSymbol, scale,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), ofReal_mul, ofReal_exp, ofReal_exp,
    ← exp_logGamma (z:=vertical 5 g/5) (by simp [rightHalfPlane, vertical])]
  simp only [ofReal_div, ofReal_one, ofReal_ofNat, ofReal_neg, ofReal_mul, div_one,
    Real.log_one, ofReal_zero, sub_zero, ← Complex.exp_add]
  congr 1
  linear_combination log_symbol g

end Fujii.FifthOrder
