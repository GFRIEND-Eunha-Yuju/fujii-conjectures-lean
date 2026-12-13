import Fujii.TangencySignedHead

/-! A finite, signed certificate for a whole quadrature block. -/

open Finset Complex

namespace Fujii.Tangency.SignedHead
open Certificate (Channel)
open SignedFixedPoint
open private node from Fujii.TangencyCertificate

private def piLoNum : ℤ := 314159265358979323846

def piDen : ℤ := 10^20

def blockCeiling (q : Channel) (k : Fin 6) : ℤ :=
  BlockInterval.headCeiling q (k.castLE (by decide : 6 ≤ 9))

/-- A negative numerator must use the upper bound for π, not the lower one. -/
def piNumer (q : Channel) (k : Fin 6) : ℤ :=
  piLoNum + if blockCeiling q k < 0 then 1 else 0

def index (k : Fin 6) (a : Fin 8) (b : Fin 32) : Fin 1536 :=
  ⟨256*k.val + 32*a.val + b.val, by omega⟩

def StripTest (q : Channel) (k : Fin 6) (a : Fin 8) (cap : ℤ) : Prop :=
  (∀ b : Fin 32, admissible q (index k a b)) ∧
    (∑ b : Fin 32, bound q (index k a b)) ≤ cap

instance (q : Channel) (k : Fin 6) (a : Fin 8) (cap : ℤ) : Decidable (StripTest q k a cap) :=
  inferInstanceAs (Decidable ((∀ b : Fin 32, admissible q (index k a b)) ∧ _ ≤ _))

private theorem sum_nodes (f : ℕ → ℝ) (k : Fin 6) :
    (∑ a : Fin 8, ∑ b : Fin 32, f (index k a b).val) =
      ∑ j ∈ Ico (256*k.val) (min 8193 (256*(k.val+1))), f j := by
  have hk : k.val < 6 := k.isLt
  rw [min_eq_right (show 256*(k.val+1) ≤ 8193 by omega)]
  let e (p : Fin 8 × Fin 32) : ℕ := (index k p.1 p.2).val
  have he : Function.Injective e := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change 256*k.val+32*a.val+b.val = 256*k.val+32*c.val+d.val at h
    have ha : a.val = c.val := by omega
    have hb : b.val = d.val := by omega
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hs : (univ : Finset (Fin 8 × Fin 32)).image e = Ico (256*k.val) (256*(k.val+1)) := by
    ext j
    simp only [mem_Ico,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      change 256*k.val+32*a.val+b.val = j at h
      omega
    · intro h
      let n := j - 256*k.val
      let a : Fin 8 := ⟨n/32, by dsimp [n]; omega⟩
      let b : Fin 32 := ⟨n%32, Nat.mod_lt _ (by decide)⟩
      exact ⟨(a,b), by dsimp [e,index,a,b,n]; omega⟩
  rw [← hs, sum_image (fun a _ b _ h => he h), ← univ_product_univ, sum_product]

private theorem signed_pi_le (q : Channel) (k : Fin 6) :
    (blockCeiling q k:ℝ) * ((piNumer q k:ℝ)/piDen) ≤ (blockCeiling q k:ℝ) * Real.pi := by
  by_cases h : blockCeiling q k < 0
  · apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast h.le)
    refine Real.pi_lt_d20.le.trans ?_
    norm_num [piNumer,piDen,piLoNum,h]
  · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast le_of_not_gt h)
    refine le_trans ?_ Real.pi_gt_d20.le
    norm_num [piNumer,piDen,piLoNum,h]

/-- Compose the signed node enclosures, retaining the sign in division by π. -/
theorem block_sound (q : Channel) (k : Fin 6) (caps : Fin 8 → ℤ)
    (h : ∀ a, StripTest q k a (caps a))
    (hcap : (∑ a : Fin 8, caps a)*piDen ≤ 32 * blockCeiling q k * piNumer q k)
    {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block q r y (k.castLE (by decide : 6 ≤ 33)) ≤ (blockCeiling q k:ℝ)/unit := by
  let denom : ℝ := 32 * Real.pi * (unit:ℝ)
  have hd : 0 < denom := mul_pos (mul_pos (by norm_num) Real.pi_pos) unit_posR
  have hstrip (a : Fin 8) : (∑ b : Fin 32, node q r y (index k a b).val) ≤ (caps a:ℝ)/denom := by
    have hsum : (∑ b : Fin 32, (bound q (index k a b):ℝ)) ≤ (caps a:ℝ) := by exact_mod_cast (h a).2
    calc
      _ ≤ ∑ b : Fin 32, (bound q (index k a b):ℝ)/denom :=
        sum_le_sum fun b _ ↦ node_le q hr hy (index k a b) ((h a).1 b)
      _ = (∑ b : Fin 32, (bound q (index k a b):ℝ))/denom := by rw [sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right hsum hd.le
  have hh : (∑ a : Fin 8, (caps a:ℝ)) * (piDen:ℝ) ≤
      32 * (blockCeiling q k:ℝ) * (piNumer q k:ℝ) := by exact_mod_cast hcap
  have hp : 0 < (piDen:ℝ) := by norm_num [piDen]
  have ht : (∑ a : Fin 8, (caps a:ℝ)) ≤ 32 * (blockCeiling q k:ℝ) * Real.pi := by
    apply ((le_div_iff₀ hp).mpr hh).trans
    simpa only [mul_assoc, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (signed_pi_le q k) (show (0:ℝ) ≤ 32 by norm_num)
  change (∑ j ∈ Ico (256*k.val) (min 8193 (256*(k.val+1))), node q r y j) ≤ _
  rw [← sum_nodes _ k]
  calc
    _ ≤ ∑ a : Fin 8, (caps a:ℝ)/denom := sum_le_sum fun a _ ↦ hstrip a
    _ = (∑ a : Fin 8, (caps a:ℝ))/denom := by rw [sum_div]
    _ ≤ (32 * (blockCeiling q k:ℝ) * Real.pi)/denom := div_le_div_of_nonneg_right ht hd.le
    _ = _ := by dsimp only [denom]; field_simp [Real.pi_pos.ne']

end Fujii.Tangency.SignedHead
