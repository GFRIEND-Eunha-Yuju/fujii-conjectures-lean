import Fujii.TangencyCertificate
import Fujii.TangencyPrimeFringe
import Fujii.TangencyMeshShift
import Fujii.TangencyGammaMajorants
import Fujii.TangencyMeshPoisson
import Fujii.KernelReality

/-! # The certificate blocks on the two-sided Mellin mesh

The positive half of the mesh includes the sample at 512 with full weight. The
sample at zero is shared between the two half-lines. `truncated` uses the same
order of factors as the Mellin integrand and the pointwise Gamma majorant. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Fujii.Tangency.Nodes

open Certificate (Channel)
open private node orderAt heightAt weight signed from Fujii.TangencyCertificate

/-- Order, including the two fixed faces of the certificate box. -/
def faceOrder (q : Channel) (r : ℝ) : ℝ := orderAt q r

/-- Log scale, including the channels frozen at the central scale. -/
def faceHeight (q : Channel) (y : ℝ) : ℝ := heightAt q y

/-- The sign of the comparison in this channel. -/
def channelSign (q : Channel) : ℝ := signed q 1

/-- The Mellin weight used by this channel on any vertical line. -/
def faceWeight : Channel → MeshShift.Weight
  | .order => .logGamma
  | .curvature => .quadratic
  | .slope | .negSlope => .linear
  | .negLeft | .right => .one

/-- The node evaluated inside `Certificate.block`. -/
def certificateNode (q : Channel) (r y : ℝ) (j : ℕ) : ℝ := node q r y j

private theorem signed_eq (q : Channel) (x : ℝ) : signed q x = channelSign q * x := by
  cases q <;> simp [signed, channelSign]

theorem abs_channelSign (q : Channel) : |channelSign q| = 1 := by
  cases q <;> norm_num [channelSign, signed]

private theorem weight_eq (q : Channel) (t : ℝ) :
    weight q t = (faceWeight q).eval (vertical 3 t) := by cases q <;> rfl

theorem faceOrder_mem (q : Channel) {r : ℝ} (hr : r ∈ orders) : faceOrder q r ∈ orders := by
  have h : orderLo ≤ orderHi := by norm_num [orderLo, orderHi]
  cases q <;> first | exact hr | exact Set.left_mem_Icc.mpr h | exact Set.right_mem_Icc.mpr h

theorem faceHeight_mem (q : Channel) {y : ℝ} (hy : y ∈ heights) : faceHeight q y ∈ heights := by
  have h : logCenter ∈ heights := by
    have hR : 0 ≤ logRadius := by norm_num [logRadius]
    exact ⟨sub_le_self _ hR, le_add_of_nonneg_right hR⟩
  cases q <;> first | exact hy | exact h

/-- The retained prime polynomial with the kernel, log scale and channel weight. -/
def truncated (q : Channel) (r y t : ℝ) : ℂ :=
  let s := vertical 3 t
  (faceWeight q).eval s * mellinSymbol 1 (faceOrder q r) s * PrimeFringe.polynomial 512 3 t *
    Complex.exp (s * (faceHeight q y : ℂ))

/-- The same function used in the finite-prime contour-shift module. -/
theorem truncated_eq_meshShift (q : Channel) (r y : ℝ) :
    truncated q r y = MeshShift.truncatedTerm (faceWeight q) 3 (faceOrder q r) (faceHeight q y)
      Certificate.primes := rfl

/-- The full line has the same face, weight and sign as the sampled expression. -/
theorem full_eq (q : Channel) (r y : ℝ) : Certificate.full q r y = channelSign q *
    (line 3 (faceOrder q r) (faceHeight q y) (fun t ↦ (faceWeight q).eval (vertical 3 t))).re := by
  unfold Certificate.full
  rw [signed_eq, funext (weight_eq q)]
  rfl

private theorem recenter (s : ℂ) (r y : ℝ) :
    Complex.exp (s * (logCenter : ℂ)) *
      Complex.exp ((r : ℂ) * logGamma s + s * ((y : ℂ) - logCenter)) =
    mellinSymbol 1 r s * Complex.exp (s * y) := by
  simp only [mellinSymbol, Complex.ofReal_one, div_one, Real.log_one, Complex.ofReal_zero, sub_zero]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- Exact signed real part at every nonnegative node, before grouping into blocks. -/
theorem certificateNode_eq (q : Channel) (r y : ℝ) (j : ℕ) :
    certificateNode q r y j = channelSign q *
      (((if j = 0 then (1/2 : ℝ) else 1) / (16 * Real.pi)) *
        (truncated q r y ((j : ℝ)/16)).re) := by
  let t : ℝ := j / 16
  let s := vertical 3 t
  have hp : (∑ p ∈ Certificate.primes, (primeCoeff p : ℂ) *
      Complex.exp (s * (Real.log (scaleCenter / p) : ℂ))) =
      Complex.exp (s * (logCenter : ℂ)) * PrimeFringe.polynomial 512 3 t :=
    PrimeFringe.mesh_prime_sum_eq 512 3 t (X := scaleCenter) (by norm_num [scaleCenter])
  dsimp only [certificateNode, node]
  rw [signed_eq, hp]
  apply congrArg (fun z : ℂ ↦ channelSign q *
    (((if j = 0 then (1/2 : ℝ) else 1) / (16 * Real.pi)) * z.re))
  calc
    _ = weight q t * PrimeFringe.polynomial 512 3 t *
        (Complex.exp (s * (logCenter : ℂ)) *
          Complex.exp ((orderAt q r : ℂ) * logGamma s + s * ((heightAt q y : ℂ) - logCenter))) := by ring
    _ = truncated q r y t := by
      rw [recenter, weight_eq]
      unfold truncated faceOrder faceHeight
      ring

private theorem adjacent_blocks (b : ℕ → ℕ) (hb : Monotone b) (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ Ico (b i) (b (i+1)), f j) = ∑ j ∈ Ico (b 0) (b n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    exact sum_Ico_consecutive f (hb (Nat.zero_le n)) (hb (Nat.le_succ n))

/-- Join all 33 blocks without dropping the singleton at index 8192. -/
theorem sum_blocks_eq_nodes (q : Channel) (r y : ℝ) :
    (∑ i : Fin 33, Certificate.block q r y i) = ∑ j ∈ range 8193, certificateNode q r y j := by
  let b (i : ℕ) := min 8193 (256*i)
  have hb : Monotone b := fun _ _ hik ↦ min_le_min_left _ (Nat.mul_le_mul_left 256 hik)
  let f := certificateNode q r y
  calc
    _ = ∑ i : Fin 33, ∑ j ∈ Ico (b i.val) (b (i.val+1)), f j := by
      apply sum_congr rfl
      intro i _
      have hi : 256 * i.val ≤ 8193 := by have h := i.isLt; omega
      simp only [Certificate.block, b, min_eq_right hi]
      rfl
    _ = ∑ i ∈ range 33, ∑ j ∈ Ico (b i) (b (i+1)), f j :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∑ j ∈ Ico (b i) (b (i+1)), f j) 33
    _ = ∑ j ∈ Ico (b 0) (b 33), f j := adjacent_blocks b hb f 33
    _ = _ := by rw [show b 0 = 0 by rfl, show b 33 = 8193 by rfl, Nat.Ico_zero_eq_range]

/-- Splitting the lattice at zero gives this one node half the positive-half weight. -/
theorem certificateNode_zero (q : Channel) (r y : ℝ) :
    certificateNode q r y 0 = channelSign q / (16 * Real.pi) * ((truncated q r y 0).re / 2) := by
  rw [certificateNode_eq]
  simp only [Nat.cast_zero, zero_div, ↓reduceIte]
  ring

/-- The last block consists of one full-weight node at frequency `512`. -/
theorem last_block_eq (q : Channel) (r y : ℝ) :
    Certificate.block q r y (32 : Fin 33) = channelSign q / (16 * Real.pi) *
      (truncated q r y 512).re := by
  have h : Certificate.block q r y (32 : Fin 33) = certificateNode q r y 8192 := by
    unfold Certificate.block
    rw [show 256 * (32 : Fin 33).val = 8192 by decide,
      show min 8193 (256 * ((32 : Fin 33).val + 1)) = 8192 + 1 by decide,
      Nat.Ico_succ_singleton, sum_singleton]
    rfl
  rw [h, certificateNode_eq, ite_eq_right (by decide : (8192 : ℕ) ≠ 0)]
  rw [Nat.cast_ofNat, show (8192 : ℝ) / 16 = 512 by norm_num]
  ring

/-- Positive-half trapezoid with half weight at zero and full weights from 1 to 8192. -/
theorem sum_blocks_eq_trapezoid (q : Channel) (r y : ℝ) :
    (∑ i : Fin 33, Certificate.block q r y i) = channelSign q / (16 * Real.pi) *
      ((truncated q r y 0).re / 2 + ∑ j ∈ Icc (1 : ℕ) 8192, (truncated q r y ((j : ℝ)/16)).re) := by
  have h : (∑ j ∈ Icc (1 : ℕ) 8192, certificateNode q r y j) = channelSign q / (16 * Real.pi) *
      ∑ j ∈ Icc (1 : ℕ) 8192, (truncated q r y ((j : ℝ)/16)).re := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≠ 0 := by have h := (mem_Icc.mp hj).1; omega
    rw [certificateNode_eq, ite_eq_right hj']
    ring
  rw [sum_blocks_eq_nodes, sum_range_eq_add_Ico (certificateNode q r y) (by decide : 0 < 8193),
    show Ico (1 : ℕ) 8193 = Icc 1 8192 from Ico_add_one_right_eq_Icc 1 8192, h, certificateNode_zero,
    mul_add]

private theorem vertical_neg (d t : ℝ) : vertical d (-t) = conj (vertical d t) := by simp [vertical]

private theorem polynomial_exp (P : ℕ) (d t : ℝ) :
    PrimeFringe.polynomial P d t = ∑ p ∈ (Icc 3 P).filter Nat.Prime,
      (primeCoeff p : ℂ) * Complex.exp (vertical d t * (Real.log (1 / p) : ℂ)) := by
  simpa only [Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
    (PrimeFringe.mesh_prime_sum_eq P d t (X := 1) one_pos).symm

/-- The signed real prime coefficients respect reflection of the frequency. -/
theorem polynomial_neg (P : ℕ) (d t : ℝ) :
    PrimeFringe.polynomial P d (-t) = conj (PrimeFringe.polynomial P d t) := by
  rw [polynomial_exp P d (-t), polynomial_exp P d t, map_sum]
  apply sum_congr rfl
  intro p _
  simp only [vertical_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]

private theorem weight_conj (w : MeshShift.Weight) {s : ℂ} (hs : 0 < s.re) :
    w.eval (conj s) = conj (w.eval s) := by
  cases w <;> simp [MeshShift.Weight.eval, logGamma_conj hs]

/-- Reflection on the actual branch of `logGamma`, for all real orders and heights. -/
theorem truncated_neg (q : Channel) (r y t : ℝ) :
    truncated q r y (-t) = conj (truncated q r y t) := by
  have hs : 0 < (vertical 3 t).re := by simp
  simp only [truncated, vertical_neg, weight_conj _ hs, mellinSymbol_conj one_pos _ hs,
    polynomial_neg, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]

/-- The same reflection after the `1/16` scaling in the Poisson mesh. -/
theorem meshTerm_neg (q : Channel) (r y u : ℝ) :
    Quadrature.meshTerm (truncated q r y) (-u) = conj (Quadrature.meshTerm (truncated q r y) u) := by
  simp only [Quadrature.meshTerm, neg_div, truncated_neg, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

/-- On the closed box each channel satisfies the uniform majorant on the line `d = 3`. -/
theorem norm_truncated_le_density (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    (t : ℝ) : ‖truncated q r y t‖ ≤ 1024 * Quadrature.density 5 |t| :=
  norm_truncated_integrand_le_density (faceWeight q) (Or.inr (Or.inl rfl))
    (faceOrder_mem q hr) (faceHeight_mem q hy) t

/-- The positive omitted samples are absolutely summable, starting at index `8193`. -/
theorem mesh_tail_pos (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Summable (fun k : ℕ ↦ ‖Quadrature.meshTerm (truncated q r y) (8193 + (k : ℝ))‖) ∧
    (∑' k : ℕ, ‖Quadrature.meshTerm (truncated q r y) (8193 + (k : ℝ))‖) ≤
      1024 * Quadrature.moment 5 512 := by
  let g (k : ℕ) := (1/16 : ℝ) * Quadrature.density 5 ((8193 + (k : ℝ))/16)
  have step (k : ℕ) : 512 + ((k : ℝ)+1)*(1/16) = (8193+k)/16 := by ring
  have sg : Summable g := by
    simpa only [g, step] using
      (Quadrature.sampled_tail (m := 5) (b := 512) (h := 1/16) (by norm_num) (by norm_num)).1
  have major (k : ℕ) : ‖Quadrature.meshTerm (truncated q r y) (8193 + (k : ℝ))‖ ≤ 1024 * g k := by
    rw [Quadrature.meshTerm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/16)]
    have h := norm_truncated_le_density q hr hy ((8193 + (k : ℝ))/16)
    rw [abs_of_nonneg (by positivity : 0 ≤ (8193 + (k : ℝ))/16)] at h
    calc _ ≤ (1/16 : ℝ) * (1024 * Quadrature.density 5 ((8193 + (k : ℝ))/16)) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
         _ = 1024 * g k := by dsimp only [g]; ring
  have hs := (sg.mul_left 1024).of_norm_bounded major
  refine ⟨hs.norm, ?_⟩
  calc _ ≤ ∑' k, 1024 * g k := hs.norm.tsum_le_tsum major (sg.mul_left 1024)
       _ = 1024 * ∑' k, g k := tsum_mul_left
       _ ≤ 1024 * Quadrature.moment 5 512 :=
          mul_le_mul_of_nonneg_left Quadrature.sample_512 (by norm_num)

/-- Conjugation gives the same absolute bound starting at index `-8193`. -/
theorem mesh_tail_neg (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Summable (fun k : ℕ ↦ ‖Quadrature.meshTerm (truncated q r y) (-(8193 + (k : ℝ)))‖) ∧
    (∑' k : ℕ, ‖Quadrature.meshTerm (truncated q r y) (-(8193 + (k : ℝ)))‖) ≤
      1024 * Quadrature.moment 5 512 := by
  simpa only [meshTerm_neg, Complex.norm_conj] using mesh_tail_pos q hr hy

private theorem posTail_index (k : ℕ) : ((k + 8193 : ℕ) : ℝ) = 8193 + (k : ℝ) := by
  rw [Nat.cast_add, Nat.cast_ofNat, add_comm]

private theorem negTail_index (k : ℕ) : -(((k + 8192 : ℕ) : ℝ) + 1) = -(8193 + (k : ℝ)) := by
  rw [Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem summable_norm_halves {f : ℝ → ℝ}
    (hp : Summable (fun k : ℕ ↦ f (8193 + (k : ℝ))))
    (hn : Summable (fun k : ℕ ↦ f (-(8193 + (k : ℝ))))) :
    Summable (fun n : ℕ ↦ f n) ∧ Summable (fun n : ℕ ↦ f (-((n : ℝ) + 1))) := by
  constructor
  · apply (summable_nat_add_iff (f := fun n : ℕ ↦ f n) 8193).mp
    exact hp.congr fun k ↦ congrArg f (posTail_index k).symm
  · apply (summable_nat_add_iff (f := fun n : ℕ ↦ f (-((n : ℝ) + 1))) 8192).mp
    exact hn.congr fun k ↦ congrArg f (negTail_index k).symm

/-- Absolute convergence of the whole integer lattice in the Poisson formula. -/
theorem summable_norm_mesh (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Summable (fun j : ℤ ↦ ‖Quadrature.meshTerm (truncated q r y) j‖) := by
  obtain ⟨hp, hn⟩ := summable_norm_halves (f := fun u ↦ ‖Quadrature.meshTerm (truncated q r y) u‖)
    (mesh_tail_pos q hr hy).1 (mesh_tail_neg q hr hy).1
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Int.cast_natCast] using hp
  · simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hn

private theorem meshTerm_re (f : ℝ → ℂ) (u : ℝ) :
    (Quadrature.meshTerm f u).re = (1/16 : ℝ) * (f (u/16)).re :=
  Complex.smul_re _ _

/-- The signed normalized real part of the finite bilateral prefix consists of all 33 blocks. -/
theorem sum_blocks_eq_mesh_prefix (q : Channel) (r y : ℝ) :
    (∑ i : Fin 33, Certificate.block q r y i) = channelSign q / (2 * Real.pi) *
      ((∑ j ∈ range 8193, Quadrature.meshTerm (truncated q r y) (j : ℝ)) +
       (∑ j ∈ range 8192, Quadrature.meshTerm (truncated q r y) (-((j : ℝ)+1)))).re := by
  let z (n : ℕ) := Quadrature.meshTerm (truncated q r y) n
  have hp : (∑ j ∈ range 8193, z j).re =
      (z 0).re + ∑ j ∈ range 8192, (z (j+1)).re := by
    rw [Complex.re_sum, sum_range_succ' (fun j ↦ (z j).re) 8192, add_comm]
  have hn : (∑ j ∈ range 8192, Quadrature.meshTerm (truncated q r y) (-((j : ℝ)+1))).re =
      ∑ j ∈ range 8192, (z (j+1)).re := by
    simp only [Complex.re_sum, meshTerm_neg, Complex.conj_re, z, Nat.cast_add, Nat.cast_one]
  have hi : (∑ j ∈ range 8192, (z (j+1)).re) = ∑ j ∈ Icc (1 : ℕ) 8192, (z j).re := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    exact sum_congr rfl (fun j _ ↦ by rw [Nat.add_comm j 1])
  rw [Complex.add_re, hp, hn, hi, sum_blocks_eq_trapezoid]
  simp only [z, meshTerm_re, Nat.cast_zero, zero_div, ← mul_sum]
  ring

/-- The complex lattice prefix. The first range includes zero and the second runs from −1 to −8192. -/
def meshPrefix (q : Channel) (r y : ℝ) : ℂ :=
  (∑ j ∈ range 8193, Quadrature.meshTerm (truncated q r y) (j : ℝ)) +
    ∑ j ∈ range 8192, Quadrature.meshTerm (truncated q r y) (-((j : ℝ) + 1))

/-- The actual certificate is the signed normalized real part of the complex prefix. -/
theorem sum_blocks_eq_normalized_meshPrefix (q : Channel) (r y : ℝ) :
    (∑ i : Fin 33, Certificate.block q r y i) =
      channelSign q * ((1 / (2 * Real.pi) : ℝ) • meshPrefix q r y).re := by
  rw [sum_blocks_eq_mesh_prefix, Complex.smul_re, smul_eq_mul]
  change channelSign q / (2 * Real.pi) * (meshPrefix q r y).re =
    channelSign q * (1 / (2 * Real.pi) * (meshPrefix q r y).re)
  ring

private theorem split_lattice (f : ℝ → ℂ) (hf : Summable (fun j : ℤ ↦ f j)) :
    (∑' j : ℤ, f j) =
      ((∑ n ∈ range 8193, f (n : ℝ)) + ∑ n ∈ range 8192, f (-((n : ℝ) + 1))) +
      ((∑' k : ℕ, f (8193 + (k : ℝ))) + ∑' k : ℕ, f (-(8193 + (k : ℝ)))) := by
  have hp : Summable (fun n : ℕ ↦ f ((n : ℤ) : ℝ)) := hf.comp_injective Nat.cast_injective
  have hn : Summable (fun n : ℕ ↦ f ((-((n : ℤ) + 1) : ℤ) : ℝ)) :=
    hf.comp_injective (i := fun n : ℕ ↦ -((n : ℤ) + 1)) (@Int.negSucc.inj)
  have h := tsum_of_nat_of_neg_add_one (f := fun j : ℤ ↦ f j) hp hn
  rw [← hp.sum_add_tsum_nat_add 8193, ← hn.sum_add_tsum_nat_add 8192] at h
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one, posTail_index, negTail_index] at h
  rw [h]
  abel

/-- The first omitted terms are the samples with indices `8193` and `-8193`. -/
theorem tsum_mesh_eq_prefix_add_tails (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    (∑' j : ℤ, Quadrature.meshTerm (truncated q r y) j) = meshPrefix q r y +
      ((∑' k : ℕ, Quadrature.meshTerm (truncated q r y) (8193 + (k : ℝ))) +
        ∑' k : ℕ, Quadrature.meshTerm (truncated q r y) (-(8193 + (k : ℝ)))) :=
  split_lattice _ (summable_norm_mesh q hr hy).of_norm

/-- Absolute error of the complex bilateral lattice before Mellin normalization. -/
theorem norm_mesh_sub_prefix_le (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    ‖(∑' j : ℤ, Quadrature.meshTerm (truncated q r y) j) - meshPrefix q r y‖ ≤
      2 * 1024 * Quadrature.moment 5 512 := by
  rw [tsum_mesh_eq_prefix_add_tails q hr hy, add_sub_cancel_left]
  obtain ⟨hp, bp⟩ := mesh_tail_pos q hr hy
  obtain ⟨hn, bn⟩ := mesh_tail_neg q hr hy
  calc _ ≤ _ := norm_add_le _ _
       _ ≤ 1024 * Quadrature.moment 5 512 + 1024 * Quadrature.moment 5 512 :=
         add_le_add ((norm_tsum_le_tsum_norm hp).trans bp) ((norm_tsum_le_tsum_norm hn).trans bn)
       _ = _ := by ring

/-- After Mellin normalization the two tails together cost `1024 * moment 5 512 / π`. -/
theorem normalized_mesh_error_le_div_pi (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    |channelSign q * ((1 / (2 * Real.pi) : ℝ) •
        (∑' j : ℤ, Quadrature.meshTerm (truncated q r y) j)).re -
      ∑ i : Fin 33, Certificate.block q r y i| ≤ 1024 * Quadrature.moment 5 512 / Real.pi := by
  let S : ℂ := ∑' j : ℤ, Quadrature.meshTerm (truncated q r y) j
  let P := meshPrefix q r y
  let c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  rw [sum_blocks_eq_normalized_meshPrefix]
  change |channelSign q * (c • S).re - channelSign q * (c • P).re| ≤ _
  rw [← mul_sub, ← Complex.sub_re, ← smul_sub, abs_mul, abs_channelSign, one_mul]
  calc |(c • (S - P)).re| ≤ ‖c • (S - P)‖ := Complex.abs_re_le_norm _
       _ = c * ‖S - P‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
       _ ≤ c * (2 * 1024 * Quadrature.moment 5 512) :=
         mul_le_mul_of_nonneg_left (norm_mesh_sub_prefix_le q hr hy) hc
       _ = _ := by dsimp only [c]; ring

/-- The integer-lattice truncation budget for every channel on the closed certificate box. -/
theorem normalized_mesh_error_le (q : Certificate.Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    |channelSign q * ((1 / (2 * Real.pi) : ℝ) •
        (∑' j : ℤ, Quadrature.meshTerm (truncated q r y) j)).re -
      ∑ i : Fin 33, Certificate.block q r y i| ≤ 1024 * Quadrature.moment 5 512 :=
  (normalized_mesh_error_le_div_pi q hr hy).trans
    (div_le_self (mul_nonneg (by norm_num) (Quadrature.moment_nonneg _ _)) (by linarith only [Real.pi_gt_three]))

end Fujii.Tangency.Nodes
