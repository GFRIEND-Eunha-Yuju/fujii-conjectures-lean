import Fujii.TangencyQuadrature

/-! Bounds on the actual signed finite blocks from height 144 through 512. -/
noncomputable section
set_option exponentiation.threshold 1024
open Finset
namespace Fujii.Tangency.BlockInterval
open Certificate (Channel)
open Nodes
open private exp_nat_mul_height_le from Fujii.TangencyGammaMajorants

/-- Squared denominators for a Gamma recurrence starting at real part three. -/
private def shiftProduct (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => shiftProduct T n * ((3+n)^2 + T^2)

private theorem shift_le (T N : ℕ) {t : ℝ} (ht : T ≤ t) :
    (shiftProduct T N : ℝ) * ‖Complex.Gamma (vertical 3 t)‖^2 ≤
      ((N+2).factorial : ℝ)^2 := by
  let z := vertical 3 t
  have hp (k : ℕ) : 0 < (z+k).re := by simp [z]; positivity
  have hrec (k : ℕ) : (shiftProduct T k : ℝ) * ‖Complex.Gamma z‖^2 ≤
      ‖Complex.Gamma (z+k)‖^2 := by
    induction k with
    | zero => simp [shiftProduct]
    | succ k ih =>
      have hfactor : (3+(k:ℝ))^2 + (T:ℝ)^2 ≤ ‖z+k‖^2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
          vertical_re, vertical_im, add_zero]
        nlinarith only [sq_nonneg (t-(T:ℝ)), mul_nonneg (Nat.cast_nonneg T) (sub_nonneg.mpr ht)]
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos (hp k)),
        norm_mul, mul_pow, shiftProduct]
      push_cast
      calc
        _ = ((3+(k:ℝ))^2 + (T:ℝ)^2) *
            ((shiftProduct T k:ℝ)*‖Complex.Gamma z‖^2) := by ring
        _ ≤ _ := mul_le_mul hfactor ih (by positivity) (by positivity)
  have hreal : (z+N).re = ((N+2:ℕ):ℝ)+1 := by simp [z]; ring
  have hg := norm_Gamma_le_real (hp N)
  rw [hreal, Real.Gamma_nat_eq_factorial] at hg
  exact (hrec N).trans (pow_le_pow_left₀ (norm_nonneg _) hg 2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem product_check : 2^580 * (Nat.factorial 1026)^2 ≤ shiftProduct 144 1024 := by
  decide +kernel

/-- Numeric decay from the exact squared recurrence on the line `3 + it`. -/
theorem norm_gamma_tail {t : ℝ} (ht : 144 ≤ t) :
    ‖Complex.Gamma (vertical 3 t)‖ ≤ 1/2^290 := by
  have h := shift_le 144 1024 ht
  let F : ℝ := (Nat.factorial 1026 : ℝ)^2
  have hF : 0 < F := by dsimp only [F]; positivity
  have hprod : (2:ℝ)^580 * F ≤ (shiftProduct 144 1024 : ℝ) := by
    dsimp only [F]; simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α:=ℝ)).mpr product_check
  have hle : (2:ℝ)^580 * ‖Complex.Gamma (vertical 3 t)‖^2 ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hF).mp
    rw [one_mul, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)).trans h
  have hh : ((2:ℝ)^290 * ‖Complex.Gamma (vertical 3 t)‖)^2 ≤ (1:ℝ)^2 := by
    rwa [mul_pow, ← pow_mul, one_pow]
  have hh' := (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).mp hh
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-- Fractional Mellin powers for every order of the closed box. -/
theorem norm_symbol_tail {r t : ℝ} (hr : r ∈ orders) (ht : 144 ≤ t) :
    ‖mellinSymbol 1 r (vertical 3 t)‖ ≤ 1/2^58 := by
  have hr₀ : (1:ℝ)/5 ≤ r := (by norm_num [orderLo] : 1/5 ≤ orderLo).trans hr.1
  have hg := norm_gamma_tail ht
  rw [norm_mellinSymbol one_pos r (by simp), Complex.ofReal_one, div_one, div_one]
  calc
    _ ≤ (1/(2:ℝ)^290)^r := Real.rpow_le_rpow (norm_nonneg _) hg (by linarith)
    _ ≤ (1/(2:ℝ)^290)^(1/5:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hr₀
    _ = 1/2^58 := by
      rw [show (1/(2:ℝ)^290) = (1/(2:ℝ)^58)^5 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), show ((5:ℕ):ℝ)*(1/5) = 1 by norm_num, Real.rpow_one]

/-- Uniform size of the four channel weights on the retained finite grid. -/
def weightBound : Channel → ℝ
  | .negLeft | .right => 1
  | .slope | .negSlope => 515
  | .order | .curvature => 516^2

private theorem weight_le (q : Channel) {t : ℝ} (t₀ : 0 ≤ t) (ht : t ≤ 512) :
    ‖(faceWeight q).eval (vertical 3 t)‖ ≤ weightBound q := by
  have htwo := (faceWeight q).norm_eval_vertical_le (d:=3) (by norm_num) t
  have hone : ‖vertical 3 t‖ ≤ 515 := by
    have h := norm_add_le (3:ℂ) ((t:ℂ)*Complex.I)
    simpa [vertical, abs_of_nonneg t₀] using h.trans (show ‖(3:ℂ)‖ + ‖(t:ℂ)*Complex.I‖ ≤ 515 by
      simp [abs_of_nonneg t₀]; linarith)
  rw [abs_of_nonneg t₀] at htwo
  have hquad : (1+3+t)^2 ≤ (516:ℝ)^2 := by gcongr; linarith
  cases q <;> first | exact htwo.trans hquad | exact hone | exact le_of_eq (norm_one : ‖(1:ℂ)‖ = 1)

/-- A bound for each actual node, including the full-weight sample at `j = 8192`. -/
theorem abs_node_tail (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    {j : ℕ} (hj : 2304 ≤ j) (hj' : j ≤ 8192) :
    |certificateNode q r y j| ≤ 2 * weightBound q / 2^58 := by
  let t : ℝ := (j:ℝ)/16
  have ht : 144 ≤ t := by
    have h : (2304:ℝ) ≤ j := by exact_mod_cast hj
    dsimp [t]; linarith
  have ht' : t ≤ 512 := by
    have h : (j:ℝ) ≤ 8192 := by exact_mod_cast hj'
    dsimp [t]; linarith
  have hW : 0 ≤ weightBound q := (norm_nonneg _).trans (weight_le q (by linarith : 0 ≤ t) ht')
  have hP := PrimeFringe.norm_prime_polynomial_strip (d:=3) (by constructor <;> norm_num) t
  have hE : ‖Complex.exp (vertical 3 t * (faceHeight q y : ℂ))‖ ≤ 64 := by
    simpa [Complex.norm_exp] using (exp_nat_mul_height_le 3 (faceHeight_mem q hy)).trans (by norm_num : (4:ℝ)^3 ≤ 64)
  have htr : ‖truncated q r y t‖ ≤ weightBound q * (1/2^58) * 1 * 64 := by
    simp only [truncated, norm_mul]
    gcongr
    · exact weight_le q (by linarith) ht'
    · exact norm_symbol_tail (faceOrder_mem q hr) ht
  have hfac : (1:ℝ) / (16 * Real.pi) ≤ 1/32 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith only [Real.pi_gt_three]
  rw [certificateNode_eq, ite_eq_right (by omega), abs_mul, abs_channelSign, one_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(16*Real.pi))]
  calc
    _ ≤ (1/32) * (weightBound q * (1/2^58) * 1 * 64) :=
      mul_le_mul hfac ((Complex.abs_re_le_norm _).trans htr) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Each of the 24 last blocks is bounded with its actual cardinality. -/
theorem abs_block_tail (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    (i : Fin 33) (hi : 9 ≤ i.val) :
    |Certificate.block q r y i| ≤ ((min 8193 (256*(i.val+1)) - 256*i.val : ℕ):ℝ) *
      (2 * weightBound q / 2^58) := by
  unfold Certificate.block
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j ∈ Ico (256*i.val) (min 8193 (256*(i.val+1))), (2 * weightBound q / 2^58) := by
      apply sum_le_sum; intro j hj
      obtain ⟨a,b⟩ := mem_Ico.mp hj
      exact abs_node_tail q hr hy (by omega) (by omega)
    _ = _ := by simp

/-- Total contribution from indices `2304..8192`, for each signed channel separately. -/
theorem abs_sum_blocks_tail (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    |∑ i : Fin 33 with 9 ≤ i.val, Certificate.block q r y i| ≤ 11778 * weightBound q / 2^58 := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply (sum_le_sum (fun i hi => abs_block_tail q hr hy i (mem_filter.mp hi).2)).trans
  rw [← sum_mul]
  have hc : (∑ i : Fin 33 with 9 ≤ i.val, ((min 8193 (256*(i.val+1)) - 256*i.val : ℕ):ℝ)) = 5889 := by
    exact_mod_cast (show (∑ i : Fin 33 with 9 ≤ i.val, (min 8193 (256*(i.val+1)) - 256*i.val)) = 5889 by decide +kernel)
  rw [hc]; apply le_of_eq; ring

end Fujii.Tangency.BlockInterval
