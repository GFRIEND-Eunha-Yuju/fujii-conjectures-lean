import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Lagrange

/-! A finite Cauchy remainder for Lagrange interpolation inside a disk. -/

noncomputable section
open Finset Complex Metric Set Polynomial
open scoped BigOperators Real
namespace Fujii.Tangency.BlockGamma

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι → ℂ}

/-- The coefficient of the sample at `a i` in a Lagrange interpolant evaluated at `z`. -/
def lagrangeCoeff (s : Finset ι) (a : ι → ℂ) (i : ι) (z : ℂ) : ℂ :=
  (Lagrange.basis s a i).eval z

/-- Product form, including evaluation points that coincide with an interpolation node. -/
theorem lagrangeCoeff_eq_prod (i : ι) (z : ℂ) :
    lagrangeCoeff s a i z = ∏ k ∈ s.erase i, (z - a k) / (a i - a k) := by
  simp [lagrangeCoeff, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    div_eq_mul_inv, mul_comm]

private theorem sum_coeff (hs : s.Nonempty) (ha : Set.InjOn a ↑s) (z : ℂ) :
    ∑ i ∈ s, lagrangeCoeff s a i z = 1 := by
  simpa only [lagrangeCoeff, Polynomial.eval_finsetSum, Polynomial.eval_one] using
    congrArg (Polynomial.eval z) (Lagrange.sum_basis ha hs)

private theorem coeff_mul_sub (hi : i ∈ s) (z : ℂ) :
    lagrangeCoeff s a i z * (z - a i) = (Lagrange.nodal s a).eval z * Lagrange.nodalWeight s a i := by
  rw [lagrangeCoeff, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi, Lagrange.nodal_eq_mul_nodal_erase hi,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

private theorem kernel_sub_interpolant (hs : s.Nonempty) (ha : Set.InjOn a ↑s)
    {w z : ℂ} (hw : ∀ i ∈ s, w ≠ a i) (hwz : w ≠ z) :
    (w - z)⁻¹ - ∑ i ∈ s, lagrangeCoeff s a i z * (w - a i)⁻¹ =
      (w - z)⁻¹ * ∏ i ∈ s, (z - a i) / (w - a i) := by
  let ratio := (Lagrange.nodal s a).eval z / (Lagrange.nodal s a).eval w
  have hr : ratio = ∏ i ∈ s, (z - a i) / (w - a i) := by
    simp only [ratio, Lagrange.eval_nodal, prod_div_distrib]
  have hnode := Lagrange.eval_nodal_not_at_node hw
  have hterm (i : ι) (hi : i ∈ s) :
      (w-z) * (lagrangeCoeff s a i z * (w-a i)⁻¹) =
        lagrangeCoeff s a i z - ratio * lagrangeCoeff s a i w := by
    have h1 := coeff_mul_sub (a := a) hi z
    have h2 := coeff_mul_sub (a := a) hi w
    have h3 : ratio * (lagrangeCoeff s a i w * (w - a i)) = lagrangeCoeff s a i z * (z - a i) := by
      rw [h1, h2]; dsimp only [ratio]; field_simp
    field_simp [sub_ne_zero.mpr (hw i hi)]
    linear_combination h3
  apply (mul_right_inj' (sub_ne_zero.mpr hwz)).mp
  rw [← hr, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hwz), Finset.mul_sum,
    Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coeff hs ha,
    sum_coeff hs ha, mul_one, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hwz)]
  ring

/-- Exact interpolation error for a holomorphic function. The evaluation point may be a node. -/
theorem interpolation_remainder {c z : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hz : z ∈ ball c R)
    (hs : s.Nonempty) (ha : Set.InjOn a ↑s) (hin : ∀ i ∈ s, a i ∈ ball c R) :
    f z - ∑ i ∈ s, lagrangeCoeff s a i z * f (a i) = (2 * π * I : ℂ)⁻¹ •
      ∮ w in C(c,R), (w-z)⁻¹ * f w * ∏ i ∈ s, (z-a i)/(w-a i) := by
  let ker (u w : ℂ) := (w-u)⁻¹ * f w
  have hR : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.mp hz)).le
  have hdis {u w : ℂ} (hu : u ∈ ball c R) (hw : w ∈ sphere c R) : w ≠ u :=
    fun h => (mem_ball.mp hu).ne (h ▸ mem_sphere.mp hw)
  have hc (u : ℂ) (hu : u ∈ ball c R) : ContinuousOn (ker u) (sphere c R) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (fun w hw => sub_ne_zero.mpr (hdis hu hw))).mul
      (hf.continuousOn.mono sphere_subset_closedBall)
  have hci (i : ι) (hi : i ∈ s) : CircleIntegrable (fun w => lagrangeCoeff s a i z * ker (a i) w) c R :=
    (continuousOn_const.mul (hc _ (hin i hi))).circleIntegrable hR
  have hval (u : ℂ) (hu : u ∈ ball c R) : (∮ w in C(c,R), ker u w) = (2*π*I:ℂ) * f u :=
    hf.circleIntegral_sub_inv_smul hu
  have hsum : (∮ w in C(c,R), ∑ i ∈ s, lagrangeCoeff s a i z * ker (a i) w) =
      ∑ i ∈ s, lagrangeCoeff s a i z * ((2*π*I:ℂ) * f (a i)) := by
    rw [circleIntegral.integral_fun_sum hci]
    refine sum_congr rfl fun i hi => ?_
    change (∮ w in C(c,R), lagrangeCoeff s a i z • ker (a i) w) = _
    rw [circleIntegral.integral_smul, hval _ (hin i hi)]; rfl
  have hcircle : (∮ w in C(c,R), (w-z)⁻¹ * f w * ∏ i ∈ s, (z-a i)/(w-a i)) =
      ∮ w in C(c,R), ker z w - ∑ i ∈ s, lagrangeCoeff s a i z * ker (a i) w := by
    apply circleIntegral.integral_congr hR
    intro w hw
    have hk := kernel_sub_interpolant hs ha (w := w) (fun i hi => hdis (hin i hi) hw) (hdis hz hw)
    have h := congrArg (fun v : ℂ => v * f w) hk
    simp only [sub_mul, Finset.sum_mul, mul_assoc] at h
    dsimp only [ker]; rw [h]; ring
  have hcont : ContinuousOn (fun w => ∑ i ∈ s, lagrangeCoeff s a i z * ker (a i) w) (sphere c R) :=
    continuousOn_finsetSum _ (fun i hi => continuousOn_const.mul (hc _ (hin i hi)))
  rw [hcircle, circleIntegral.integral_sub ((hc z hz).circleIntegrable hR) (hcont.circleIntegrable hR),
    hval z hz, hsum]
  have hfac : ∑ i ∈ s, lagrangeCoeff s a i z * ((2*π*I:ℂ) * f (a i)) =
      (2*π*I:ℂ) * ∑ i ∈ s, lagrangeCoeff s a i z * f (a i) := by
    rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hfac, ← mul_sub, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

end Fujii.Tangency.BlockGamma
