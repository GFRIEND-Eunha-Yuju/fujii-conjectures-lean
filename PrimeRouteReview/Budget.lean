import PrimeRouteReview.Finite
import PrimeRouteReview.WeakSquares

noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set Filter EffectiveAssembly EffectiveSquares LargeScaleArithmetic CubeBounds DusartBound
open private scaled_remainder_eq from Fujii.EffectiveAssembly
open private positivePart positivePart_le credit remainder_eq coeff_eq sixth_eq from Fujii.LargeScaleArithmetic

/-- No rounding of the square coefficient before budgeting the three remainder terms. -/
theorem scaled_weak {a c X : ℝ} (ha : 10 ≤ a) (hX : (10 : ℝ)^6 ≤ X)
    (hM : MangoldtUpperAt a X) (hS : WeakSquareAt c a X) :
    (log X)^2 / sqrt X * expRace a X ≤ log X * (max (oscillation a (log X)) 0 - squareMean a) +
      0.44 - 2*c*squareMean a + 0.003 + remainder (log X) := by
  let y := log X
  let s := sqrt X
  let v := max (oscillation a y) 0
  let m := squareMean a
  have hpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hy : 0 < y := log_pos (lt_of_lt_of_le (by norm_num) hX)
  have hs : 0 < s := sqrt_pos_of_pos hpos
  change (∑' n : ℕ, mangoldtTerm a X n) ≤ s/y * (v + 0.44/y) + 100/(s*y) at hM
  change s/y^2 * ((y+2*c)*m - 0.003) - 1/2 ≤ oddPrimeSquares a X / 2 at hS
  have hprime : expRace a X ≤ s/y * (v + 0.44/y) + 100/(s*y) - s/y^2*((y+2*c)*m-0.003) +
      (2*X^(1/3:ℝ)/45-2) := by
    linarith only [expRace_lt_mangoldt_sub_squares ha hX, hM, hS, cube_offset_rounding]
  have herr : y^2/s*(100/(s*y)) = 100*y/X := calc
    _ = 100*y/s^2 := by field_simp [hy.ne', hs.ne']
    _ = _ := by rw [show s^2 = X from sq_sqrt hpos.le]
  calc
    y^2/s * expRace a X ≤ _ := mul_le_mul_of_nonneg_left hprime (div_nonneg (sq_nonneg y) hs.le)
    _ = y*(v-m)+0.44-2*c*m+0.003+(y^2/s*(2*X^(1/3:ℝ)/45-2)+100*y/X) := by
      rw [← herr]; field_simp [hy.ne', hs.ne']; ring
    _ = _ := by rw [scaled_remainder_eq hpos]

private theorem rem_le_pos {l y : ℝ} (hl : 12 ≤ l) (hy : l ≤ y) : remainder y ≤ positivePart l := by
  rw [remainder_eq]
  exact (sub_le_self _ (show 0 ≤ credit y by unfold credit; positivity)).trans (positivePart_le hl hy)

/-- Numeric enclosures use exact rational interval arithmetic (no native evaluation). -/
theorem remainder_at_27 {y : ℝ} (hy : 27 ≤ y) : remainder y < 0.360 := by
  apply (rem_le_pos (by norm_num) hy).trans_lt
  simp only [positivePart]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq]
  dyadic_interval (native := false) [prec := 40]

theorem remainder_at_45 {y : ℝ} (hy : 45 ≤ y) : remainder y < 0.050 := by
  apply (rem_le_pos (by norm_num) hy).trans_lt
  simp only [positivePart]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq]
  dyadic_interval (native := false) [prec := 40]

/-- General sufficient coefficient budget. A strict upper remainder enclosure allows equality
in the rational budget. The ordinary prime hypothesis is local to the moving real window. -/
theorem margin_of_budget (h : RH4) {X c r : ℝ} (hx : (10:ℝ)^6 ≤ X) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hR : remainder (log X) < r) (hcR : 1.243 + r ≤ 1.943*c) (hπ : WeakWindow c X) :
    expRace alphaStar X < -0.8*sqrt X/(log X)^2 := by
  have ha := (alphaStar_spec h).1.1.le
  have hx1 : 1 < X := lt_of_lt_of_le (by norm_num) hx
  have hy := log_pos hx1
  have hs := sqrt_pos_of_pos (zero_lt_one.trans hx1)
  have hd := scaled_weak ha hx (criticalMangoldt h hx1) (weakSquare_of_window ha hx hc hc1 hπ)
  have hm := squareMean_gt_09715 ha
  have hv := (alphaStar_isLUB_oscillation h).1 (Set.mem_range_self (log X))
  have hv' : max (oscillation alphaStar (log X)) 0 ≤ squareMean alphaStar := max_le hv (by linarith)
  have hneg := mul_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr hv')
  have hm' := mul_le_mul_of_nonneg_left hm.le hc
  have hsc : (log X)^2/sqrt X*expRace alphaStar X < -0.8 := by linarith only [hd, hneg, hm', hR, hcR]
  apply (lt_div_iff₀ (sq_pos_of_pos hy)).mpr
  rw [mul_comm (expRace alphaStar X)]; apply (div_lt_iff₀ hs).mp
  convert hsc using 1; ring

theorem margin_fiveSixths_of_window (h : RH4) {X : ℝ} (hx : (2:ℝ)^39 ≤ X)
    (hπ : WeakWindow (5/6) X) : expRace alphaStar X < -0.8*sqrt X/(log X)^2 := by
  have hy := log_le_log (by norm_num) hx
  rw [log_pow] at hy; norm_num at hy
  apply margin_of_budget h ((by norm_num : (10:ℝ)^6 ≤ 2^39).trans hx) (by norm_num) (by norm_num)
    (remainder_at_27 (by linarith [log_two_gt_d9])) (by norm_num) hπ

theorem margin_twoThirds_of_window (h : RH4) {X : ℝ} (hx : (10:ℝ)^6 ≤ X) (hy : 45 ≤ log X)
    (hπ : WeakWindow (2/3) X) : expRace alphaStar X < -0.8*sqrt X/(log X)^2 :=
  margin_of_budget h hx (by norm_num) (by norm_num) (remainder_at_45 hy) (by norm_num) hπ

private theorem weaken_count {c t : ℝ} (ht : 0 ≤ t) (hc : c ≤ 1) (hh : dusartMinorant t ≤ primeCount t) :
    t/log t + c*t/(log t)^2 ≤ primeCount t := by
  apply le_trans _ hh
  unfold dusartMinorant
  gcongr; linarith [mul_le_mul_of_nonneg_right hc ht]

/-- It suffices to bound ordinary primes with coefficient 5/6 only on an unspecified bounded
open interval above the frozen certificate. The right endpoint is existential, not effective. -/
theorem exists_bounded_prime_obligation : ∃ B : ℝ, 2097751 ≤ B ∧ ∀ (_ : RH4),
    (∀ t ∈ Ioo (2097751:ℝ) B, t/log t + (5/6)*t/(log t)^2 ≤ primeCount t) →
    (∀ X > 0, expRace alphaStar X < 0) ∧
    (∀ X : ℝ, (10:ℝ)^6 ≤ X → expRace alphaStar X < -0.8*sqrt X/(log X)^2) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 eventually_dusartMinorant_le_primeCount
  refine ⟨max 2097751 b, le_max_left .., ?_⟩
  intro h hπ
  have hall {X : ℝ} (hx : (10:ℝ)^6 ≤ X) : expRace alphaStar X < -0.8*sqrt X/(log X)^2 := by
    rcases le_or_gt X ((2:ℝ)^39) with hs | hs
    · exact expRace_large_of_inputs (alphaStar_spec h).1.1.le hx (criticalMangoldt h (lt_of_lt_of_le (by norm_num) hx))
        (squareLowerAt_up_to_two_pow_39 (alphaStar_spec h).1.1.le hx hs) (alphaStar_isLUB_oscillation h)
    apply margin_fiveSixths_of_window h hs.le
    intro t hl _
    have ht := (square_cutoff_gt_599 (log_le_log (by norm_num) hx)).le.trans hl
    rcases le_or_gt t (2097751:ℝ) with hf | hf
    · exact weaken_count (by linarith) (by norm_num) (dusartMinorant_le_primeCount_up_to_2097751 ht hf)
    rcases lt_or_ge t (max 2097751 b) with hm | hm
    · exact hπ t ⟨hf,hm⟩
    · exact weaken_count (by linarith) (by norm_num) (hb t ((le_max_right ..).trans hm))
  refine ⟨?_, fun _ hx => hall hx⟩
  intro X hX
  rcases le_or_gt X ((10:ℝ)^6) with hs | hs
  · exact expRace_finite_scales (alphaStar_spec h).1.1.le (alphaStar_spec h).1.2.le hX (by norm_num at hs; exact hs)
  · exact (hall hs.le).trans (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sqrt_pos_of_pos hX))
      (sq_pos_of_pos (log_pos (lt_trans (by norm_num) hs))))

end Fujii.PrimeRouteReview
