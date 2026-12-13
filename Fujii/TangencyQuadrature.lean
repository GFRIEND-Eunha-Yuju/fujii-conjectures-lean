import Fujii.TangencyPrimeQuadrature
import Fujii.TangencyMeshAlias
import Fujii.TangencyNodes
import Fujii.TangencyConsequences

/-! # Uniform quadrature for the six signed Mellin comparisons in §4 -/

noncomputable section
open Finset
open Fujii.Tangency.Quadrature Fujii.Tangency.Nodes
namespace Fujii.Tangency.Certificate

-- Keep the 8193-term mesh symbolic while comparing its real projections.
attribute [local irreducible] meshPrefix block full

private theorem signed_real_part {L P : ℂ} {c e : ℝ} (hc : |c| = 1) (h : ‖L - P‖ < e) :
    |c * L.re - c * P.re| < e := by
  rw [← mul_sub, abs_mul, hc, one_mul, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt h

private theorem upper_of_abs_sub {x y e : ℝ} (h : |x - y| < e) : x ≤ y + e := by
  linarith only [(abs_lt.mp h).2]

/-- The signed real projection of each full Mellin line differs from its 33 retained
blocks by strictly less than `10⁻¹⁸`, uniformly on the closed parameter box. -/
theorem abs_full_sub_blocks_lt (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    |full q r y - ∑ i : Fin 33, block q r y i| < 1 / 10^18 := by
  let w := faceWeight q
  let u := faceOrder q r
  let v := faceHeight q y
  let L := line 3 u v (fun t ↦ w.eval (vertical 3 t))
  let P := MeshShift.truncatedLine w 3 u v primes
  let grid := ∑' j : ℤ, meshTerm (truncated q r y) j
  let pref := meshPrefix q r y
  let c : ℝ := 1 / (2 * Real.pi)
  let A : ℝ := 4^16 / (15 * 512^15) * 20000 * moment 17 0
  let B : ℝ := 1024 * moment 5 512
  let D : ℝ := 4096 * moment 5 0 / (Real.exp (32 * Real.pi) - 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : 2 * c ≤ 1 := by
    dsimp only [c]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (moment_nonneg _ _)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num) (moment_nonneg _ _))
    (sub_nonneg.mpr ((Real.one_lt_exp_iff.mpr (by positivity)).le))
  have hLP : ‖L - P‖ ≤ A := prime_cutoff_error w (faceOrder_mem q hr) (faceHeight_mem q hy)
  have hPG : ‖P - c • grid‖ ≤ c * D := MeshAlias.certificatePrimes_mesh_error_normalized w
    (faceOrder_mem q hr) (faceHeight_mem q hy)
  have hGP : ‖grid - pref‖ ≤ 2 * B := by
    simpa only [B, mul_assoc] using (norm_mesh_sub_prefix_le q hr hy)
  have hnormalized : ‖c • grid - c • pref‖ ≤ B := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
    calc c * ‖grid - pref‖ ≤ c * (2 * B) := mul_le_mul_of_nonneg_left hGP hc
         _ = (2 * c) * B := by ring
         _ ≤ B := mul_le_of_le_one_left hB hc'
  have h : ‖L - c • pref‖ ≤ A + B + D := by
    have hPD := hPG.trans (mul_le_of_le_one_left hD (by linarith only [hc,hc']))
    linarith only [norm_sub_le_norm_sub_add_norm_sub L P (c • pref),
      norm_sub_le_norm_sub_add_norm_sub P (c • grid) (c • pref), hLP, hPD, hnormalized]
  have hbudget : A + B + D < 1 / (10 : ℝ)^18 := total_budget
  have hnorm : ‖L - c • pref‖ < 1 / (10 : ℝ)^18 :=
    lt_of_le_of_lt (a := ‖L - c • pref‖) (b := A + B + D) (c := 1 / (10 : ℝ)^18) h hbudget
  have hsign : |channelSign q * L.re - channelSign q * (c • pref).re| < 1 / (10 : ℝ)^18 :=
    @signed_real_part L (c • pref) (channelSign q) (1 / (10 : ℝ)^18) (abs_channelSign q) hnorm
  have hfull : full q r y = channelSign q * L.re := full_eq q r y
  have hblocks : (∑ i : Fin 33, block q r y i) = channelSign q * (c • pref).re :=
    sum_blocks_eq_normalized_meshPrefix q r y
  rw [hfull, hblocks]
  exact hsign

/-- One-sided quadrature error required by the integer certificate. -/
theorem quadratureError : QuadratureError := by
  intro q r hr y hy
  exact upper_of_abs_sub (x := full q r y) (y := ∑ i : Fin 33, block q r y i) (e := (1:ℝ)/10^18)
    (abs_full_sub_blocks_lt q (r := r) (y := y) hr hy)

/-- A verified upper enclosure of the finite blocks suffices for the unique stationary zero. -/
theorem uniqueBoxTangency_of_blockEnclosures (hb : BlockEnclosures) :
    OpenQuestions.uniqueBoxTangency :=
  uniqueBoxTangency_of_comparisons (lineComparisons_of_block_certificate hb quadratureError)

end Fujii.Tangency.Certificate
