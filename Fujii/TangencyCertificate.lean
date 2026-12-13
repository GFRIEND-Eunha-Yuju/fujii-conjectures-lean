import Fujii.TangencyBox

/-! # Integer certificate for the six one-sided Mellin comparisons

`block_certificate.py` rounds each finite block upwards after multiplying by `10^24`.
The table has 33 blocks of at most 256 frequency nodes. The last block contains only
`t = 512`. Lean checks the integer margins including a uniform `10⁻¹⁸` integration
allowance. The analytic inputs are stated on the actual finite sums and Mellin lines.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace Fujii.Tangency.Certificate

/-- Two signed evaluations of the center slope encode its absolute value. -/
inductive Channel where
  | order | curvature | slope | negSlope | negLeft | right
  deriving DecidableEq

private def orderAt : Channel → ℝ → ℝ
  | .negLeft, _ => orderLo
  | .right, _ => orderHi
  | _, r => r

private def heightAt : Channel → ℝ → ℝ
  | .order, y | .curvature, y => y
  | _, _ => logCenter

private def signed (q : Channel) (x : ℝ) : ℝ :=
  match q with
  | .negLeft | .negSlope => -x
  | _ => x

private def weight : Channel → (ℝ → ℂ)
  | .order => fun t ↦ logGamma (vertical 3 t)
  | .curvature => fun t ↦ vertical 3 t ^ 2
  | .slope | .negSlope => vertical 3
  | .negLeft | .right => fun _ ↦ 1

/-- Exact set of odd primes in the finite mesh. -/
def primes : Finset ℕ := (Icc 3 512).filter Nat.Prime

theorem primes_card : primes.card = 96 := by decide +kernel

private def node (q : Channel) (r y : ℝ) (j : ℕ) : ℝ :=
  let t : ℝ := j / 16
  let s := vertical 3 t
  let primeSum := ∑ p ∈ primes, (primeCoeff p : ℂ) * Complex.exp (s * Real.log (scaleCenter / p))
  let amplitude := Complex.exp ((orderAt q r : ℂ) * logGamma s + s * (heightAt q y - logCenter))
  let factor : ℝ := (if j = 0 then 1/2 else 1) / (16 * Real.pi)
  signed q (factor * (weight q t * primeSum * amplitude).re)

/-- Consecutive blocks partition the 8193 nonnegative nodes of the real-part trapezoid. -/
def block (q : Channel) (r y : ℝ) (i : Fin 33) : ℝ :=
  ∑ j ∈ Ico (256*i.val) (min 8193 (256*(i.val+1))), node q r y j

/-- Full signed Mellin line on the matching face of the paper's box. -/
def full (q : Channel) (r y : ℝ) : ℝ :=
  signed q (line 3 (orderAt q r) (heightAt q y) (weight q)).re

/-- Exact outward integer bounds in units of `10⁻²⁴`, one vector per signed quantity. -/
def ceilings : Channel → Vector ℤ 33
-- BEGIN ARB TABLE
  | .order => ⟨#[
      -5777328327607223645705807, 582581808796417360968198, -2568965244393177971171, 32626321634102744760,
      176905556410343974, 915412649548480, -8990279799908, -1945708443,
      280169312, -1427970, 3725, 7,
      0, 1, 1, 0,
      1, 1, 1, 1,
      1, 1, 1, 1,
      1, 1, 1, 1,
      1, 0, 0, 0,
      0], rfl⟩
  | .curvature => ⟨#[
      -26472154674257851739574711, 5422449106274859143060784, -100298734481156208917627, 64861596875686271559,
      -4400247637625483511, -55416719137993704, -351516147435955, 1447658381669,
      -4167702546, -9667718, -50823, 1709,
      -8, 1, 1, 0,
      0, 0, 1, 1,
      1, 1, 1, 1,
      1, 1, 1, 1,
      0, 0, 1, 1,
      1], rfl⟩
  | .slope => ⟨#[
      -59801841394639638747638, 58907441933616316265046, 883357339909827757190, 10889234564342963858,
      89156373266329280, 577826749432765, -1043931305011, -6583429623,
      83429352, -352359, 955, -2,
      0, 1, 0, 0,
      1, 1, 1, 1,
      0, 1, 0, 0,
      1, 1, 1, 1,
      1, 1, 0, 0,
      0], rfl⟩
  | .negSlope => ⟨#[
      59801847953651448535543, -58907440619655794897493, -883357315026933187717, -10889234302156557713,
      -89156370777804223, -577826729213159, 1043931411908, 6583430281,
      -83429347, 352360, -954, 3,
      1, 0, 1, 1,
      0, 0, 0, 0,
      1, 0, 1, 1,
      0, 0, 0, 0,
      0, 0, 1, 1,
      1], rfl⟩
  | .negLeft => ⟨#[
      -18885817013826091399989, 18985948423358892741226, -100118661283148548963, -11577395413544033,
      -1192819685213267, -9217066660525, -38240003421, 111164971,
      -308111, -511, -2, 1,
      0, 1, 1, 0,
      0, 0, 1, 1,
      1, 1, 1, 1,
      1, 1, 1, 0,
      0, 0, 0, 1,
      1], rfl⟩
  | .right => ⟨#[
      18885816897627899349100, -18985948411837820773430, 100118661229296781648, 11577396040031397,
      1192819688504351, 9217066676826, 38240003232, -111164970,
      308112, 512, 3, 0,
      1, 0, 0, 1,
      1, 1, 0, 0,
      0, 0, 0, 0,
      0, 0, 0, 1,
      1, 1, 1, 0,
      0], rfl⟩
-- END ARB TABLE

/-- Target strict upper bounds in the same integer units as `ceilings`. -/
def limit : Channel → ℤ
  | .order => -4 * 10^24
  | .curvature => -10 * 10^24
  | .slope | .negSlope => 10^17
  | .negLeft => -3 * 10^13
  | .right => -7 * 10^13

/-- The six exact integer totals have room for the full quadrature budget `10⁶ / 10²⁴`. -/
theorem integerMargins (q : Channel) :
    (∑ i : Fin 33, (ceilings q).get i) + 10^6 < limit q := by
  cases q <;> decide +kernel

/-- Required finite enclosure at each block on the designated portion of the box. -/
def BlockEnclosures : Prop := ∀ q r, r ∈ orders → ∀ y, y ∈ heights → ∀ i,
  block q r y i ≤ (((ceilings q).get i : ℤ) : ℝ) / 10^24

/-- Required uniform upper error from prime truncation, sampling and discretization. -/
def QuadratureError : Prop := ∀ q r, r ∈ orders → ∀ y, y ∈ heights →
  full q r y ≤ (∑ i : Fin 33, block q r y i) + 1/10^18

private theorem full_lt (hb : BlockEnclosures) (he : QuadratureError)
    (q : Channel) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    full q r y < (limit q : ℝ) / 10^24 := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 33)))
    (fun i _ ↦ hb q r hr y hy i)
  rw [← Finset.sum_div] at hsum
  have hm : (∑ i : Fin 33, (((ceilings q).get i : ℤ) : ℝ)) + 10^6 < (limit q : ℝ) := by
    exact_mod_cast integerMargins q
  have hh := he q r hr y hy
  linarith only [hh, hsum, hm]

/-- Applying the finite enclosure and quadrature inputs to the checked table supplies
all five comparisons used by `existsUnique_stationaryZero`. -/
theorem lineComparisons_of_block_certificate (hb : BlockEnclosures) (he : QuadratureError) :
    LineComparisons := by
  have hc : logCenter ∈ heights := by
    constructor <;> dsimp only [logRadius] <;> linarith
  have hlh : orderLo ≤ orderHi := by norm_num [orderLo, orderHi]
  have hl : orderLo ∈ orders := Set.left_mem_Icc.mpr hlh
  have hr : orderHi ∈ orders := Set.right_mem_Icc.mpr hlh
  constructor
  · intro r hr y hy
    have h := full_lt hb he .order hr hy
    norm_num [full, signed, orderAt, heightAt, weight, limit] at h
    exact h
  · intro r hr y hy
    have h := full_lt hb he .curvature hr hy
    norm_num [full, signed, orderAt, heightAt, weight, limit] at h
    exact h
  · intro r hr
    have lower := full_lt hb he .negSlope hr hc
    have upper := full_lt hb he .slope hr hc
    norm_num [full, signed, orderAt, heightAt, weight, limit] at lower upper ⊢
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have h := full_lt hb he .negLeft hl hc
    norm_num [full, signed, orderAt, heightAt, weight, limit] at h ⊢
    linarith only [h]
  · have h := full_lt hb he .right hr hc
    norm_num [full, signed, orderAt, heightAt, weight, limit] at h ⊢
    linarith only [h]

end Fujii.Tangency.Certificate
