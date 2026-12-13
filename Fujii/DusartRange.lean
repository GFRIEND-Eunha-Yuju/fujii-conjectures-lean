import Fujii.DusartBound

/-! # Finite overlap for the effective prime count

Each certificate counts a half-open block of 32768 integers and bounds the minorant
on the corresponding closed real interval. The right count is the input to the
next block. All the count and comparison certificates are reduced by the kernel.
-/

namespace Fujii.DusartBound

open Real
open Fujii.EffectiveSquares (primeCount dusartMinorant)
open Fujii.EffectiveAssembly (SquareLowerAt)
open private covers covers_sound count_before_599 blockMass blockMass_spec from Fujii.DusartBound

private def Segment (l c r e : ℕ) : Prop :=
  Nat.primeCounting' l = c → Nat.primeCounting' r = e ∧
    ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ r → dusartMinorant x ≤ primeCount x

private theorem segment_join {l c m d r e : ℕ} (left : Segment l c m d)
    (right : Segment m d r e) : Segment l c r e := by
  intro h
  obtain ⟨hm, hl⟩ := left h
  obtain ⟨hr, hu⟩ := right hm
  refine ⟨hr, fun x hx hx' => ?_⟩
  rcases le_total x (m : ℝ) with hxm | hmx
  · exact hl x hx hxm
  · exact hu x hmx hx'

private theorem segment_check (n c e : ℕ) (hl : 599 ≤ n) (hr : n+2^15 ≤ 3000001)
    (hm : c + blockMass n 15 = e) (hc : covers n c 15 = true) : Segment n c (n+2^15) e := by
  intro h
  refine ⟨?_, fun _ hx hx' => covers_sound hl hr h hc hx hx'⟩
  rw [blockMass_spec hr, h, hm]

set_option maxRecDepth 65536

private abbrev Block (n c e : ℕ) := Segment n c (n+2^15) e

local macro "certify_block" : tactic => `(tactic|
  exact segment_check _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem block00 : Block 599 108 3574 := by certify_block
private theorem block01 : Block 33367 3574 6602 := by certify_block
private theorem block02 : Block 66135 6602 9494 := by certify_block
private theorem block03 : Block 98903 9494 12297 := by certify_block
private theorem block04 : Block 131671 12297 15054 := by certify_block
private theorem block05 : Block 164439 15054 17751 := by certify_block
private theorem block06 : Block 197207 17751 20435 := by certify_block
private theorem block07 : Block 229975 20435 23051 := by certify_block
private theorem block08 : Block 262743 23051 25652 := by certify_block
private theorem block09 : Block 295511 25652 28270 := by certify_block
private theorem block10 : Block 328279 28270 30829 := by certify_block
private theorem block11 : Block 361047 30829 33385 := by certify_block
private theorem block12 : Block 393815 33385 35889 := by certify_block
private theorem block13 : Block 426583 35889 38417 := by certify_block
private theorem block14 : Block 459351 38417 40933 := by certify_block
private theorem block15 : Block 492119 40933 43427 := by certify_block
private theorem block16 : Block 524887 43427 45896 := by certify_block
private theorem block17 : Block 557655 45896 48385 := by certify_block
private theorem block18 : Block 590423 48385 50843 := by certify_block
private theorem block19 : Block 623191 50843 53269 := by certify_block
private theorem block20 : Block 655959 53269 55715 := by certify_block
private theorem block21 : Block 688727 55715 58151 := by certify_block
private theorem block22 : Block 721495 58151 60560 := by certify_block
private theorem block23 : Block 754263 60560 62986 := by certify_block
private theorem block24 : Block 787031 62986 65402 := by certify_block
private theorem block25 : Block 819799 65402 67802 := by certify_block
private theorem block26 : Block 852567 67802 70211 := by certify_block
private theorem block27 : Block 885335 70211 72594 := by certify_block
private theorem block28 : Block 918103 72594 74975 := by certify_block
private theorem block29 : Block 950871 74975 77326 := by certify_block
private theorem block30 : Block 983639 77326 79714 := by certify_block
private theorem block31 : Block 1016407 79714 82073 := by certify_block
private theorem block32 : Block 1049175 82073 84421 := by certify_block
private theorem block33 : Block 1081943 84421 86798 := by certify_block
private theorem block34 : Block 1114711 86798 89132 := by certify_block
private theorem block35 : Block 1147479 89132 91512 := by certify_block
private theorem block36 : Block 1180247 91512 93841 := by certify_block
private theorem block37 : Block 1213015 93841 96149 := by certify_block
private theorem block38 : Block 1245783 96149 98501 := by certify_block
private theorem block39 : Block 1278551 98501 100831 := by certify_block
private theorem block40 : Block 1311319 100831 103153 := by certify_block
private theorem block41 : Block 1344087 103153 105451 := by certify_block
private theorem block42 : Block 1376855 105451 107780 := by certify_block
private theorem block43 : Block 1409623 107780 110093 := by certify_block
private theorem block44 : Block 1442391 110093 112398 := by certify_block
private theorem block45 : Block 1475159 112398 114739 := by certify_block
private theorem block46 : Block 1507927 114739 117013 := by certify_block
private theorem block47 : Block 1540695 117013 119304 := by certify_block
private theorem block48 : Block 1573463 119304 121583 := by certify_block
private theorem block49 : Block 1606231 121583 123875 := by certify_block
private theorem block50 : Block 1638999 123875 126171 := by certify_block
private theorem block51 : Block 1671767 126171 128454 := by certify_block
private theorem block52 : Block 1704535 128454 130704 := by certify_block
private theorem block53 : Block 1737303 130704 132975 := by certify_block
private theorem block54 : Block 1770071 132975 135266 := by certify_block
private theorem block55 : Block 1802839 135266 137561 := by certify_block
private theorem block56 : Block 1835607 137561 139846 := by certify_block
private theorem block57 : Block 1868375 139846 142105 := by certify_block
private theorem block58 : Block 1901143 142105 144385 := by certify_block
private theorem block59 : Block 1933911 144385 146642 := by certify_block
private theorem block60 : Block 1966679 146642 148897 := by certify_block
private theorem block61 : Block 1999447 148897 151164 := by certify_block
private theorem block62 : Block 2032215 151164 153428 := by certify_block
private theorem block63 : Block 2064983 153428 155653 := by certify_block

private theorem group0 : Segment 599 108 262743 23051 :=
  (segment_join (segment_join (segment_join block00 block01) (segment_join block02 block03)) (segment_join (segment_join block04 block05) (segment_join block06 block07)))

private theorem group1 : Segment 262743 23051 524887 43427 :=
  (segment_join (segment_join (segment_join block08 block09) (segment_join block10 block11)) (segment_join (segment_join block12 block13) (segment_join block14 block15)))

private theorem group2 : Segment 524887 43427 787031 62986 :=
  (segment_join (segment_join (segment_join block16 block17) (segment_join block18 block19)) (segment_join (segment_join block20 block21) (segment_join block22 block23)))

private theorem group3 : Segment 787031 62986 1049175 82073 :=
  (segment_join (segment_join (segment_join block24 block25) (segment_join block26 block27)) (segment_join (segment_join block28 block29) (segment_join block30 block31)))

private theorem group4 : Segment 1049175 82073 1311319 100831 :=
  (segment_join (segment_join (segment_join block32 block33) (segment_join block34 block35)) (segment_join (segment_join block36 block37) (segment_join block38 block39)))

private theorem group5 : Segment 1311319 100831 1573463 119304 :=
  (segment_join (segment_join (segment_join block40 block41) (segment_join block42 block43)) (segment_join (segment_join block44 block45) (segment_join block46 block47)))

private theorem group6 : Segment 1573463 119304 1835607 137561 :=
  (segment_join (segment_join (segment_join block48 block49) (segment_join block50 block51)) (segment_join (segment_join block52 block53) (segment_join block54 block55)))

private theorem group7 : Segment 1835607 137561 2097751 155653 :=
  (segment_join (segment_join (segment_join block56 block57) (segment_join block58 block59)) (segment_join (segment_join block60 block61) (segment_join block62 block63)))

/-- Inclusive prime counting at every real argument of the certified closed interval. -/
theorem dusartMinorant_le_primeCount_up_to_2097751 {x : ℝ} (hx : 599 ≤ x) (hx' : x ≤ 2097751) :
    dusartMinorant x ≤ primeCount x := by
  have allBlocks := segment_join (segment_join (segment_join group0 group1) (segment_join group2 group3))
    (segment_join (segment_join group4 group5) (segment_join group6 group7))
  exact (allBlocks count_before_599).2 x hx hx'

/-- The square estimate follows from finite counting alone throughout this scale range. -/
theorem squareLowerAt_up_to_two_pow_39 {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X)
    (hX' : X ≤ (2:ℝ)^39) : SquareLowerAt a X := by
  apply squareLowerAt_of_window ha hX
  intro t hl hu
  apply dusartMinorant_le_primeCount_up_to_2097751
  · exact (Fujii.LargeScaleArithmetic.square_cutoff_gt_599 (log_le_log (by norm_num) hX)).le.trans hl
  · have hp : 0 < X := (by norm_num : (0:ℝ) < 10^6).trans_le hX
    have h := log_le_log hp hX'
    rw [log_pow] at h
    have h' : 17 * log X / 32 ≤ log ((2:ℝ)^21) := by
      rw [log_pow]; norm_num at h ⊢; linarith [log_two_gt_d9]
    exact hu.trans ((exp_le_exp.mpr h').trans ((exp_log (by norm_num : (0:ℝ)<2^21)).le.trans (by norm_num)))

end Fujii.DusartBound
