import Fujii.TangencyBlockIntervalMagnitude

/-! The five box comparisons using only the signed low-frequency entries of the mixed table. -/
noncomputable section
open Finset
namespace Fujii.Tangency.BlockInterval
open Certificate (Channel)
open private signed orderAt heightAt weight from Fujii.TangencyCertificate

/-- Extra room for a low-frequency block, in units of `10⁻²⁴`. The two slope channels assign more of the same total allowance to the first block. -/
def slackUnits (q : Channel) (k : Fin 9) : ℤ :=
  match q with
  | .order | .curvature => 10^23
  | .slope | .negSlope => ![225 * 10^13, 10^15, 5 * 10^14, 5 * 10^14,
      5 * 10^14, 0, 0, 0, 0] k
  | .negLeft | .right => 10^10

/-- A low-frequency signed enclosure may use the channel's extra rounding room. -/
def headCeiling (q : Channel) (k : Fin 9) : ℤ :=
  (mixedCeiling q).get k + if k.val < magnitudeStart q then slackUnits q k else 0

private def weightInteger : Channel → ℤ
  | .order | .curvature => 516^2
  | .slope | .negSlope => 515
  | .negLeft | .right => 1

/-- Integer arithmetic for the head, the entire finite tail and the contour error on each face. -/
theorem integerBudgets (q : Channel) :
    ((∑ k : Fin 9, headCeiling q k) + 10^6) * 2^58 + 11778 * weightInteger q * 10^24 <
      Certificate.limit q * 2^58 := by cases q <;> decide +kernel

/-- The low-frequency signed entries required on a given face. -/
def LowBlocks (q : Channel) : Prop := ∀ r, r ∈ orders → ∀ y, y ∈ heights →
  ∀ k : Fin 9, k.val < magnitudeStart q →
    Certificate.block q r y (k.castLE (by decide : 9 ≤ 33)) ≤ (headCeiling q k : ℝ)/10^24

private theorem head_partition (f : Fin 33 → ℝ) :
    ∑ i : Fin 33, f i = (∑ k : Fin 9, f (k.castLE (by decide))) + ∑ i : Fin 33 with 9 ≤ i.val, f i := by
  let e := fun k : Fin 9 => k.castLE (by decide : 9 ≤ 33)
  have he : Function.Injective e := fun i j h => Fin.ext (congrArg (fun x : Fin 33 => x.val) h)
  have hs : (univ : Finset (Fin 9)).image e = (univ : Finset (Fin 33)).filter (fun i => i.val < 9) := by
    decide +kernel
  have h := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin 33))) (fun i => i.val < 9) f
  rw [← hs,sum_image (fun a _ b _ hh => he hh)] at h
  simpa only [e,Nat.not_lt] using h.symm

/-- One channel at a time, after using the proved quadrature and all its magnitude entries. -/
theorem full_lt_limit_of_lowBlocks (q : Channel) (hb : LowBlocks q) {r y : ℝ}
    (hr : r ∈ orders) (hy : y ∈ heights) : Certificate.full q r y < (Certificate.limit q : ℝ)/10^24 := by
  have head : (∑ k : Fin 9, Certificate.block q r y (k.castLE (by decide))) ≤
      (∑ k : Fin 9, (headCeiling q k : ℝ))/10^24 := by
    rw [Finset.sum_div]
    apply sum_le_sum
    intro k _
    by_cases hk : k.val < magnitudeStart q
    · exact hb r hr y hy k hk
    · simpa only [headCeiling, ite_eq_right hk, add_zero] using block_le_mixedCeiling q hr hy k (Nat.le_of_not_gt hk)
  have tail := (le_abs_self _).trans (abs_sum_blocks_tail q hr hy)
  have quadrature := Certificate.quadratureError q r hr y hy
  rw [head_partition] at quadrature
  have budget := (Int.cast_lt (R:=ℝ)).mpr (integerBudgets q)
  push_cast at budget
  have hw : (weightInteger q : ℝ) = weightBound q := by cases q <;> norm_num [weightInteger,weightBound]
  rw [hw] at budget
  linarith only [budget,head,tail,quadrature]

/-- The 27 low-frequency entries suffice for all five comparisons in the original box. -/
theorem lineComparisons_of_lowBlocks (hb : ∀ q, LowBlocks q) : LineComparisons := by
  have hc : logCenter ∈ heights := by constructor <;> dsimp only [logRadius] <;> linarith
  have hlh : orderLo ≤ orderHi := by norm_num [orderLo, orderHi]
  have hl := Set.left_mem_Icc.mpr hlh
  have hr := Set.right_mem_Icc.mpr hlh
  constructor
  · intro r hr y hy
    have h := full_lt_limit_of_lowBlocks .order (hb _) hr hy
    norm_num [Certificate.full,signed,orderAt,heightAt,weight,Certificate.limit] at h
    exact h
  · intro r hr y hy
    have h := full_lt_limit_of_lowBlocks .curvature (hb _) hr hy
    norm_num [Certificate.full,signed,orderAt,heightAt,weight,Certificate.limit] at h
    exact h
  · intro r hr
    have lo := full_lt_limit_of_lowBlocks .negSlope (hb _) hr hc
    have hi := full_lt_limit_of_lowBlocks .slope (hb _) hr hc
    norm_num [Certificate.full,signed,orderAt,heightAt,weight,Certificate.limit] at lo hi ⊢
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have h := full_lt_limit_of_lowBlocks .negLeft (hb _) hl hc
    norm_num [Certificate.full,signed,orderAt,heightAt,weight,Certificate.limit] at h ⊢
    linarith only [h]
  · have h := full_lt_limit_of_lowBlocks .right (hb _) hr hc
    norm_num [Certificate.full,signed,orderAt,heightAt,weight,Certificate.limit] at h ⊢
    linarith only [h]

end Fujii.Tangency.BlockInterval
