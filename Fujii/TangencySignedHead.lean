import Fujii.TangencySignedFixedPoint
import Fujii.TangencyGammaHeadAggregate
import Fujii.TangencyMeshPrimeVerified
import Fujii.TangencyBlockIntervalComparison
import Mathlib.Analysis.Real.Pi.Bounds

/-! Signed fixed-point bounds for the low-frequency mesh in the original tangency box. -/

open Finset Complex
open Fujii.SharpnessHardySigns (Gaussian point mulDiv mulDiv_error)

namespace Fujii.Tangency.SignedHead
open Certificate (Channel)
open SignedFixedPoint
open private node signed orderAt heightAt weight from Fujii.TangencyCertificate

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

private def gammaDen : ℤ := 2^272
private def orderDen : ℤ := 10^11

def gamma (j : Fin 1536) : Gaussian :=
  mulDiv (BlockGamma.Literal.headCenter j) (unit,0) gammaDen

private theorem gamma_approx (j : Fin 1536) :
    ‖logGamma (vertical 3 ((j.val:ℝ)/16)) - point (gamma j) unit‖ ≤ 3/(unit:ℝ) := by
  let g := BlockGamma.Literal.headCenter j
  have h := BlockGamma.Literal.logGamma_headCenter_error j
  have h' : ‖logGamma (vertical 3 ((j.val:ℝ)/16)) - point g gammaDen‖ ≤ 2/(gammaDen:ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |(logGamma (vertical 3 ((j.val:ℝ)/16))).re - (g.1:ℝ)/(gammaDen:ℝ)| +
      |(logGamma (vertical 3 ((j.val:ℝ)/16))).im - (g.2:ℝ)/(gammaDen:ℝ)| ≤ 2/(gammaDen:ℝ)
    rw [show (gammaDen:ℝ) = (2:ℝ)^272 by norm_num [gammaDen]]
    rw [show (2:ℝ)/(2:ℝ)^272 = 1/(2:ℝ)^272 + 1/(2:ℝ)^272 by ring]
    exact add_le_add h.1 h.2
  have hround := mulDiv_error g (unit,0) (show 0 < gammaDen by decide) unit_pos
  rw [point_real_self unit_pos,mul_one] at hround
  exact (norm_sub_le_norm_sub_add_norm_sub _ (point g gammaDen) _).trans
    ((add_le_add h' hround).trans (by norm_num [gammaDen,unit]))

def orderNum : Channel → ℤ
  | .negLeft => 21977173175
  | .right => 21977173177
  | _ => 21977173176

def varyOrder : Channel → Bool
  | .negLeft | .right => false
  | _ => true

def varyHeight : Channel → Bool
  | .order | .curvature => true
  | _ => false

def argument (q : Channel) (g : Gaussian) : Gaussian :=
  (4 * orderNum q * g.1 - orderDen * unit, 4 * orderNum q * g.2)

def argumentDen : ℤ := 4 * orderDen * unit

theorem argumentDen_pos : 0 < argumentDen := by decide

private theorem point_argument (q : Channel) (g : Gaussian) :
    point (argument q g) argumentDen + (1/4:ℂ) =
      (((orderNum q:ℝ)/(orderDen:ℝ):ℝ):ℂ) * point g unit := by
  apply Complex.ext <;> simp only [argument,argumentDen,point,add_re,add_im,mul_re,mul_im,
    ofReal_re,ofReal_im,zero_mul,sub_zero] <;>
    push_cast <;> norm_num [orderDen,unit,div_re,div_im] <;> ring

def orderDrift (q : Channel) (g : Gaussian) : ℤ :=
  if varyOrder q then mass g / orderDen + 1 else 0

def heightDrift (q : Channel) (j : ℕ) : ℤ :=
  if varyHeight q then (unit / 160000) * (48 + (j:ℤ)) else 0

def drift (q : Channel) (j : Fin 1536) : ℤ := 3 + orderDrift q (gamma j) + heightDrift q j.val

private theorem orderAt_abs_le (q : Channel) {r : ℝ} (hr : r ∈ orders) :
    |orderAt q r| ≤ 1 := by
  obtain ⟨h1,h2⟩ := hr
  norm_num [orderLo,orderHi] at h1 h2
  cases q <;> simp only [orderAt] <;> apply abs_le.mpr <;> constructor <;> norm_num [orderLo,orderHi] <;> linarith only [h1,h2]

private theorem orderAt_offset (q : Channel) {r : ℝ} (hr : r ∈ orders) :
    |orderAt q r - (orderNum q:ℝ)/(orderDen:ℝ)| ≤ if varyOrder q then 1/(orderDen:ℝ) else 0 := by
  obtain ⟨h1,h2⟩ := hr
  norm_num [orderLo,orderHi] at h1 h2
  cases q <;> simp only [orderAt,orderNum,varyOrder] <;> norm_num [orderLo,orderHi,orderDen] <;>
    (apply abs_le.mpr; constructor <;> linarith only [h1,h2])

private theorem heightAt_offset (q : Channel) {y : ℝ} (hy : y ∈ heights) :
    |heightAt q y - logCenter| ≤ if varyHeight q then logRadius else 0 := by
  obtain ⟨h1,h2⟩ := hy
  cases q <;> simp only [heightAt,varyHeight, ite_true, Bool.false_eq_true, ite_false] <;>
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

private theorem vertical_mass (j : ℕ) : ‖vertical 3 ((j:ℝ)/16)‖ ≤ 3+(j:ℝ)/16 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_eq
  simp [vertical, abs_of_nonneg (show 0 ≤ (j:ℝ)/16 by positivity)]

private theorem orderDrift_sound (q : Channel) {r : ℝ} (hr : r ∈ orders) (g : Gaussian) :
    ‖((orderAt q r - (orderNum q:ℝ)/(orderDen:ℝ) : ℝ):ℂ) * point g unit‖ ≤
      (orderDrift q g : ℝ)/unit := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := orderAt_offset q hr
  have hu := unit_posR
  unfold orderDrift
  by_cases hq : varyOrder q = true
  · rw [ite_eq_left hq] at h ⊢
    apply (mul_le_mul h (norm_point_le_mass g unit_pos) (norm_nonneg _) (by norm_num [orderDen])).trans
    have hfloor := floor_le (mass g) orderDen (by decide)
    push_cast
    convert (div_le_div_iff_of_pos_right hu).mpr hfloor using 1; ring
  · rw [ite_eq_right hq] at h ⊢
    simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (point g unit))

private theorem heightDrift_sound (q : Channel) {y : ℝ} (hy : y ∈ heights) (j : ℕ) :
    ‖vertical 3 ((j:ℝ)/16) * ((heightAt q y - logCenter : ℝ):ℂ)‖ ≤
      (heightDrift q j : ℝ)/unit := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := heightAt_offset q hy
  unfold heightDrift
  by_cases hq : varyHeight q = true
  · rw [ite_eq_left hq] at h ⊢
    apply (mul_le_mul (vertical_mass j) h (abs_nonneg _) (by positivity)).trans_eq
    have he : ((unit / 160000 : ℤ):ℝ) = (unit:ℝ)/160000 := by norm_num [unit]
    push_cast
    rw [he,logRadius]
    field_simp [unit_posR.ne']; ring
  · rw [ite_eq_right hq] at h ⊢
    simpa using mul_le_mul_of_nonneg_left h (norm_nonneg (vertical 3 ((j:ℝ)/16)))

private theorem argument_sound (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    (j : Fin 1536) :
    ‖(orderAt q r : ℂ) * logGamma (vertical 3 ((j.val:ℝ)/16)) +
       vertical 3 ((j.val:ℝ)/16) * (heightAt q y - logCenter) -
       (point (argument q (gamma j)) argumentDen + (1/4:ℂ))‖ ≤ (drift q j : ℝ)/unit := by
  let s := vertical 3 ((j.val:ℝ)/16)
  let g := point (gamma j) unit
  let r₀ : ℝ := (orderNum q:ℝ)/(orderDen:ℝ)
  rw [point_argument]
  change ‖(orderAt q r : ℂ) * logGamma s + s * (heightAt q y - logCenter) - (r₀:ℂ)*g‖ ≤ _
  rw [show (orderAt q r : ℂ) * logGamma s + s * (heightAt q y - logCenter) - (r₀:ℂ)*g =
    (((orderAt q r:ℂ) * (logGamma s-g)) + ((orderAt q r-r₀:ℝ):ℂ)*g) +
       s * ((heightAt q y - logCenter:ℝ):ℂ) by push_cast; ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  have hg : ‖(orderAt q r:ℂ) * (logGamma s-g)‖ ≤ 3/(unit:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul (orderAt_abs_le q hr) (gamma_approx j)
      (norm_nonneg (logGamma s-g)) zero_le_one
  apply (add_le_add (add_le_add hg (orderDrift_sound q hr (gamma j))) (heightDrift_sound q hy j.val)).trans_eq
  simp only [drift,Int.cast_add,Int.cast_ofNat,add_div]

def weightCenter (q : Channel) (j : Fin 1536) : Gaussian :=
  let z : ℤ := j.val
  match q with
  | .order => gamma j
  | .curvature => ((48^2-z*z)*(unit/256),96*z*(unit/256))
  | .slope | .negSlope => (3*unit,z*(unit/16))
  | .negLeft | .right => (unit,0)

def weightRadius : Channel → ℤ
  | .order => 3
  | _ => 0

private theorem vertical_point (j : ℕ) :
    vertical 3 ((j:ℝ)/16) = point (3*unit,(j:ℤ)*(unit/16)) unit := by
  apply Complex.ext <;> simp [vertical,point] <;> norm_num [unit]; ring

private theorem vertical_sq_point (j : ℕ) :
    vertical 3 ((j:ℝ)/16)^2 = point ((48^2-(j:ℤ)*(j:ℤ))*(unit/256),96*(j:ℤ)*(unit/256)) unit := by
  rw [pow_two]
  apply Complex.ext <;> simp [vertical,point] <;> norm_num [unit] <;> ring

private theorem weight_sound (q : Channel) (j : Fin 1536) :
    ‖weight q ((j.val:ℝ)/16) - point (weightCenter q j) unit‖ ≤ (weightRadius q:ℝ)/unit := by
  cases q with
  | order => exact gamma_approx j
  | curvature =>
    change ‖vertical 3 ((j.val:ℝ)/16)^2 - point _ unit‖ ≤ (0:ℝ)/unit
    change ‖vertical 3 ((j.val:ℝ)/16)^2 - point ((48^2-(j.val:ℤ)*j.val)*(unit/256),96*(j.val:ℤ)*(unit/256)) unit‖ ≤ _
    rw [vertical_sq_point j.val, sub_self, norm_zero,zero_div]
  | slope | negSlope => simp [weight,weightCenter,weightRadius, ← vertical_point]
  | negLeft | right => simp [weight,weightCenter,weightRadius,point_real_self unit_pos]

def admissible (q : Channel) (j : Fin 1536) : Prop :=
  (argument q (gamma j)).1 ≤ 0 ∧ mass (argument q (gamma j)) ≤ 128*argumentDen ∧
    100 * drift q j ≤ unit

instance (q : Channel) (j : Fin 1536) : Decidable (admissible q j) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _))

-- All rounding, including the weights and signed real part, is at the same denominator.
def coefficient : Channel → ℤ
  | .negSlope | .negLeft => -1
  | _ => 1

def multiplicity (j : ℕ) : ℤ := if j = 0 then 1 else 2

def bound (q : Channel) (j : Fin 1536) : ℤ :=
  let w := weightCenter q j
  let p := MeshPrimes.headCenter j.val
  let u := mulDiv w p unit
  let e := productRadius w p (weightRadius q) 1000
  let a := expCenter (argument q (gamma j)) argumentDen
  let f := expRadius a (drift q j)
  let v := mulDiv u a unit
  multiplicity j.val * (coefficient q * v.1 + productRadius u a e f)

private theorem signed_eq (q : Channel) (x : ℝ) : signed q x = (coefficient q : ℝ) * x := by
  cases q <;> norm_num [signed,coefficient]

private theorem signed_re_le (q : Channel) {z : ℂ} {v : Gaussian} {e : ℤ}
    (h : ‖z - point v unit‖ ≤ (e:ℝ)/unit) :
    signed q z.re ≤ ((coefficient q:ℝ)*(v.1:ℝ)+e)/unit := by
  have h' := (Complex.abs_re_le_norm (z - point v unit)).trans h
  change |z.re - (v.1:ℝ)/unit| ≤ (e:ℝ)/unit at h'
  obtain ⟨h₁,h₂⟩ := abs_le.mp h'
  cases q <;> simp only [signed,coefficient,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,add_div,neg_div] <;> linarith only [h₁,h₂]

/-- A checked integer bound encloses a signed node, not its absolute value. -/
theorem node_le (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    (j : Fin 1536) (hj : admissible q j) :
    node q r y j.val ≤ (bound q j:ℝ)/(32 * Real.pi * (unit:ℝ)) := by
  let t : ℝ := (j.val:ℝ)/16
  let s := vertical 3 t
  let w := weightCenter q j
  let p := MeshPrimes.headCenter j.val
  let u := mulDiv w p unit
  let e := productRadius w p (weightRadius q) 1000
  let a := expCenter (argument q (gamma j)) argumentDen
  let f := expRadius a (drift q j)
  let v := mulDiv u a unit
  let z := Complex.exp ((orderAt q r:ℂ)*logGamma s + s*(heightAt q y-logCenter))
  have hp0 := MeshPrimes.polynomial_headCenter_error j.val j.isLt
  have hu : (unit:ℝ) = (10:ℝ)^24 := by norm_num [unit]
  rw [← hu] at hp0
  have hp : ‖MeshPrimes.polynomial j.val - point p unit‖ ≤ (1000:ℤ)/ (unit:ℝ) := hp0
  have ha : ‖z - point a unit‖ ≤ (f:ℝ)/unit :=
    exp_perturbed_sound a (expCenter_sound _ argumentDen_pos hj.1 hj.2.1)
      (argument_sound q hr hy j) hj.2.2
  have hw : ‖weight q t * MeshPrimes.polynomial j.val - point u unit‖ ≤ (e:ℝ)/unit :=
    product_sound w p (weight_sound q j) hp
  have hv : ‖(weight q t * MeshPrimes.polynomial j.val)*z - point v unit‖ ≤
      (productRadius u a e f:ℝ)/unit := product_sound u a hw ha
  have hh := signed_re_le q hv
  change signed q (((if j.val = 0 then (1/2:ℝ) else 1)/(16*Real.pi)) *
    ((weight q t * MeshPrimes.polynomial j.val)*z).re) ≤ _
  have hd : (0:ℝ) < 32*Real.pi := by positivity
  rw [signed_eq q (_ * _), mul_left_comm, ← signed_eq q]
  have hs : (if j.val = 0 then (1/2:ℝ) else 1)/(16*Real.pi) =
      (multiplicity j.val:ℝ)/(32*Real.pi) := by by_cases h : j.val = 0 <;> simp [multiplicity,h] <;> ring
  rw [hs]
  have hm : 0 ≤ (multiplicity j.val:ℝ) := by unfold multiplicity; split_ifs <;> norm_num
  apply (mul_le_mul_of_nonneg_left hh (div_nonneg hm hd.le)).trans_eq
  rw [show bound q j = multiplicity j.val * (coefficient q * v.1 + productRadius u a e f) by rfl]
  push_cast
  ring

end Fujii.Tangency.SignedHead
