import Fujii.TangencyBlockIntervalTable

/-! Exact magnitude enclosures for the higher frequency blocks among the first nine. -/
open Finset
namespace Fujii.Tangency.BlockInterval
open Certificate (Channel)
open Nodes
open private shiftProduct shift_le from Fujii.TangencyBlockIntervalTail
open private norm_term_le from Fujii.TangencyPrimeFringe
open private exp_nat_mul_height_le from Fujii.TangencyGammaMajorants

/-- On the actual line of the mesh the sum of the absolute prime coefficients is at most `1/16`. -/
theorem mesh_prime_mass (t : ℝ) : ‖PrimeFringe.polynomial 512 3 t‖ ≤ 1/16 := by
  have hs : (∑ p ∈ Certificate.primes, (1:ℚ)/(p:ℚ)^3) ≤ 1/16 := by decide +kernel
  have hsr := (Rat.cast_le (K:=ℝ)).mpr hs
  push_cast at hsr
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun p : ℕ => (1:ℝ)/(p:ℝ)^3) _).trans hsr
  intro p hp
  have hp' := (mem_Icc.mp (mem_filter.mp hp).1).1
  have h := norm_term_le (n:=p) (by omega) 3 t
  rwa [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_ofNat, ← one_div] at h

private theorem gamma_cell_bound {T : ℕ} (lo : 32 ≤ T) (hi : T < 144) {t : ℝ} (ht : T ≤ t) :
    ‖Complex.Gamma (vertical 3 t)‖ ≤ 1/(2:ℝ)^gammaBits T := by
  have h := shift_le T 2048 ht
  let F : ℝ := (Nat.factorial 2050 : ℝ)^2
  have hF : 0 < F := by dsimp only [F]; positivity
  have hc : (2:ℝ)^(2*gammaBits T) * F ≤ (shiftProduct T 2048 : ℝ) := by
    dsimp only [F]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α:=ℝ)).mpr (gamma_product_check T lo hi)
  have hh : (2:ℝ)^(2*gammaBits T) * ‖Complex.Gamma (vertical 3 t)‖^2 ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hF).mp
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans h
  have hh' : ((2:ℝ)^gammaBits T * ‖Complex.Gamma (vertical 3 t)‖)^2 ≤ (1:ℝ)^2 := by
    rwa [mul_pow,← pow_mul,Nat.mul_comm (gammaBits T) 2,one_pow]
  have hle := (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).mp hh'
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-- The certified number of bits of decay after taking the order in the closed box. -/
def symbolBits (T : ℕ) : ℕ := 7 * gammaBits T / 32

private theorem symbol_cell_bound {T : ℕ} (lo : 32 ≤ T) (hi : T < 144) {t r : ℝ}
    (ht : T ≤ t) (hr : r ∈ orders) : ‖mellinSymbol 1 r (vertical 3 t)‖ ≤ 1/(2:ℝ)^symbolBits T := by
  have hr₀ : (7:ℝ)/32 ≤ r := (by norm_num [orderLo] : 7/32 ≤ orderLo).trans hr.1
  have hm : 32 * symbolBits T ≤ 7 * gammaBits T := by unfold symbolBits; omega
  have hc : (symbolBits T:ℝ) ≤ (gammaBits T:ℝ)*r := by
    have h : (32:ℝ) * symbolBits T ≤ 7 * gammaBits T := by exact_mod_cast hm
    linarith only [h,mul_le_mul_of_nonneg_left hr₀ (Nat.cast_nonneg (gammaBits T) (α:=ℝ))]
  rw [norm_mellinSymbol one_pos r (by simp), Complex.ofReal_one, div_one, div_one]
  apply (Real.rpow_le_rpow (norm_nonneg _) (gamma_cell_bound lo hi ht) (by linarith : 0 ≤ r)).trans
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),one_div]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc

/-- Degree of the elementary bound for the weight in a unit height cell. -/
def weightDegree : Channel → ℕ
  | .order | .curvature => 2
  | .slope | .negSlope => 1
  | .negLeft | .right => 0

private theorem weight_cell_bound (q : Channel) {T : ℕ} {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ T+1) :
    ‖(faceWeight q).eval (vertical 3 t)‖ ≤ (5+(T:ℝ)) ^ weightDegree q := by
  have hquadratic := (faceWeight q).norm_eval_vertical_le (d:=3) (by norm_num) t
  rw [abs_of_nonneg hlo] at hquadratic
  have hq : (1+3+t)^2 ≤ (5+(T:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hhi]) 2
  have hlin : ‖vertical 3 t‖ ≤ 5+(T:ℝ) := by
    apply (norm_add_le (3:ℂ) ((t:ℂ)*Complex.I)).trans
    simp [abs_of_nonneg hlo]; linarith
  cases q <;> simp only [weightDegree,pow_one,pow_zero] <;>
    first | exact hquadratic.trans hq | exact hlin | exact (norm_one (α:=ℂ)).le

/-- Rational absolute contribution allowed for one full-weight sample in height cell `T`. -/
def cellCap (q : Channel) (T : ℕ) : ℚ := (5+(T:ℚ)) ^ weightDegree q / (12*2^symbolBits T)

theorem abs_node_cell (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    {j : ℕ} (hj : 512 ≤ j) (hj' : j < 2304) :
    |certificateNode q r y j| ≤ (cellCap q (j/16) : ℝ) := by
  let T := j/16
  let t : ℝ := j/16
  have lo : 32 ≤ T := by dsimp only [T]; omega
  have hi : T < 144 := by dsimp only [T]; omega
  have h1 : (T:ℝ) ≤ t := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr; exact_mod_cast (show T*16 ≤ j by dsimp [T]; omega)
  have h2 : t ≤ (T:ℝ)+1 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr; exact_mod_cast (show j ≤ (T+1)*16 by dsimp [T]; omega)
  have hw := weight_cell_bound q (by positivity : 0 ≤ t) h2
  have hs := symbol_cell_bound lo hi h1 (faceOrder_mem q hr)
  have hp := mesh_prime_mass t
  have he : ‖Complex.exp (vertical 3 t * (faceHeight q y:ℂ))‖ ≤ 64 := by
    simpa [Complex.norm_exp] using (exp_nat_mul_height_le 3 (faceHeight_mem q hy)).trans (by norm_num : (4:ℝ)^3 ≤ 64)
  have hu : ‖truncated q r y t‖ ≤ (5+(T:ℝ))^weightDegree q * (1/2^symbolBits T) * (1/16) * 64 := by
    simp only [truncated,norm_mul]; gcongr
  have hfac : (1:ℝ)/(16*Real.pi) ≤ 1/48 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith only [Real.pi_gt_three]
  rw [certificateNode_eq,ite_eq_right (by omega),abs_mul,abs_channelSign,one_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(16*Real.pi))]
  apply (mul_le_mul hfac ((Complex.abs_re_le_norm _).trans hu) (abs_nonneg _) (by norm_num)).trans_eq
  simp only [cellCap,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,T]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem magnitude_ceiling_check (q : Channel) : ∀ k : Fin 9, magnitudeStart q ≤ k.val →
    (∑ j ∈ Ico (256*k.val) (256*(k.val+1)), cellCap q (j/16)) ≤ ((mixedCeiling q).get k : ℚ)/10^24 := by
  cases q <;> decide +kernel

/-- The integer ceiling used by the mixed table for each of its magnitude entries. -/
theorem block_le_mixedCeiling (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    (k : Fin 9) (hk : magnitudeStart q ≤ k.val) :
    Certificate.block q r y (k.castLE (by decide : 9 ≤ 33)) ≤ ((mixedCeiling q).get k : ℝ)/10^24 := by
  have hmin : 2 ≤ magnitudeStart q := by cases q <;> decide
  have hi : min 8193 (256*(k.val+1)) = 256*(k.val+1) := by omega
  unfold Certificate.block
  rw [Fin.val_castLE,hi]
  have hc := (Rat.cast_le (K:=ℝ)).mpr (magnitude_ceiling_check q k hk)
  push_cast at hc
  apply (sum_le_sum (g:=fun j => (cellCap q (j/16):ℝ)) _).trans hc
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  exact (le_abs_self _).trans (abs_node_cell q hr hy (by omega) (by omega))

end Fujii.Tangency.BlockInterval
