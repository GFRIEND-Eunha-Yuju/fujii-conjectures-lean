import Fujii.EffectiveSquares
import Fujii.ExplicitFormulaBridge
import Fujii.FiniteRace

/-! # The effective prime-counting input for Lemma 2.1

We use the inclusive `primeCount` and the same real `dusartMinorant` as the
square window. The analytic comparison retains the base point 2 of `liFromTwo`.
The PNT supplies an existential cutoff and implied constant. A separate kernel-checked
certificate covers the real interval `[599, 131671]`. Abel summation reduces the
remaining half-line to a concrete one-sided Chebyshev estimate. The last section
applies the certified and asymptotic bounds to the original square window.
-/

noncomputable section

namespace Fujii.DusartBound

open Filter MeasureTheory Real Set
open Fujii.EffectiveSquares (DusartLower599 dusartMinorant primeCount)
open Fujii.ExplicitFormulaBridge (liFromTwo primeCounting_sub_liFromTwo_isBigO)

private lemma hasDerivAt_li {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt liFromTwo (1 / log x) x := by
  have hc (t : ℝ) (ht : 1 < t) : ContinuousAt (fun u => 1 / log u) t :=
    continuousAt_const.div (continuousAt_log (by linarith)) (log_pos ht).ne'
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact fun t ht => (hc t (one_lt_two.trans_le ht.1)).continuousWithinAt
  · exact (measurable_const.div measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc x (one_lt_two.trans_le hx)

private lemma hasDerivAt_minorant {x : ℝ} (hx : 1 < x) :
    HasDerivAt dusartMinorant (1 / log x - 2 / (log x)^3) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl := (log_pos hx).ne'
  have hlog := hasDerivAt_log hx0
  convert ((hasDerivAt_id x).div hlog hl).add
    ((hasDerivAt_id x).div (hlog.pow 2) (pow_ne_zero _ hl)) using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    field_simp
    ring

private lemma hasDerivAt_thirdTerm {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => t / (log t)^3) ((log x - 3) / (log x)^4) x := by
  have hx0 := (zero_lt_one.trans hx).ne'
  have hl := (log_pos hx).ne'
  convert (hasDerivAt_id x).div ((hasDerivAt_log hx0).pow 3) (pow_ne_zero _ hl) using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    field_simp
    ring

/-- The smooth lower bound increases on the entire range in Dusart's statement. -/
theorem dusartMinorant_monoOn : MonotoneOn dusartMinorant (Ici 599) := by
  have h (x : ℝ) (hx : x ∈ Ici 599) := hasDerivAt_minorant (x := x)
    (lt_of_lt_of_le (by norm_num) hx)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx599 : 599 ≤ x := interior_subset hx
  have hl : 2 ≤ log x := by
    have h8 := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ)^3 ≤ x by linarith)
    norm_num at h8
    linarith [Real.log_two_gt_d9]
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ log x by linarith) (show 0 ≤ (log x)^2 - 2 by nlinarith)]

/-- A lower bound for the continuous logarithmic integral with its integration constant. -/
theorem liFromTwo_thirdTerm_lower {x : ℝ} (hx : 2 ≤ x) :
    dusartMinorant x + 2 * (x / (log x)^3) - 20 ≤ liFromTwo x := by
  let g := fun t : ℝ => liFromTwo t - dusartMinorant t - 2 * (t / (log t)^3)
  have hd (t : ℝ) (ht : t ∈ Ici 2) : HasDerivAt g (6 / (log t)^4) t := by
    have ht1 := one_lt_two.trans_le (show 2 ≤ t from ht)
    have hl := (log_pos ht1).ne'
    convert ((hasDerivAt_li ht).sub (hasDerivAt_minorant ht1)).sub
      ((hasDerivAt_thirdTerm ht1).const_mul 2) using 1
    field_simp
    ring
  have hm : MonotoneOn g (Ici 2) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ => by positivity)
  have hg := hm (show (2 : ℝ) ∈ Ici 2 by simp) hx hx
  have h2 : (0.69 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hbase : dusartMinorant 2 + 2 * (2 / (log 2)^3) ≤ 20 := calc
    _ ≤ 2 / (0.69 : ℝ) + 2 / 0.69^2 + 2 * (2 / 0.69^3) := by unfold dusartMinorant; gcongr
    _ ≤ _ := by norm_num
  dsimp [g] at hg
  rw [show liFromTwo 2 = 0 by simp [liFromTwo]] at hg
  linarith only [hg, hbase]

/-- From this explicit point on, the integral exceeds the minorant by at least one
third-order term. This statement concerns the smooth integral alone. -/
theorem minorant_add_thirdTerm_le_liFromTwo {x : ℝ} (hx : 32768 ≤ x) :
    dusartMinorant x + x / (log x)^3 ≤ liFromTwo x := by
  have hl : log (32768 : ℝ) = 15 * log 2 := by
    rw [show (32768 : ℝ) = 2 ^ 15 by norm_num, log_pow]; norm_num
  have hge (t : ℝ) (ht : t ∈ Ici 32768) : 3 ≤ log t := by
    have hlog := log_le_log (by norm_num : (0 : ℝ) < 32768) ht
    rw [hl] at hlog
    linarith [Real.log_two_gt_d9]
  have hd (t : ℝ) (ht : t ∈ Ici 32768) := hasDerivAt_thirdTerm (x := t)
    (lt_of_lt_of_le (by norm_num) ht)
  have hm : MonotoneOn (fun t : ℝ => t / (log t)^3) (Ici 32768) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => div_nonneg (sub_nonneg.mpr (hge _ (interior_subset ht))) (by positivity))
  have hstart : 20 ≤ (32768 : ℝ) / (log 32768)^3 := by
    have hlt : log (32768 : ℝ) ≤ 11 := by linarith [Real.log_two_lt_d9]
    rw [le_div_iff₀ (pow_pos (log_pos (by norm_num)) _)]
    calc
      _ ≤ 20 * (11 : ℝ)^3 := by gcongr
      _ ≤ _ := by norm_num
  have h := hstart.trans (hm (show (32768 : ℝ) ∈ Ici 32768 by simp) hx hx)
  linarith only [liFromTwo_thirdTerm_lower (show 2 ≤ x by linarith), h]

/-- Transfer an anchored, one-sided PNT error estimate with its constants intact. -/
theorem dusartMinorant_le_of_pnt_error {x C : ℝ} (hx : 32768 ≤ x) (hC : C ≤ log x)
    (hπ : liFromTwo x - primeCount x ≤ C * (x / (log x)^4)) :
    dusartMinorant x ≤ primeCount x := by
  have hl := log_pos (show 1 < x by linarith)
  have hscale : C * (x / (log x)^4) ≤ x / (log x)^3 := calc
    _ ≤ log x * (x / (log x)^4) := by gcongr
    _ = _ := by field_simp
  linarith only [hπ, hscale, minorant_add_thirdTerm_le_liFromTwo hx]

/-- Unconditional at infinity, with the same inclusive step function as the effective target. -/
theorem eventually_dusartMinorant_le_primeCount :
    ∀ᶠ x : ℝ in atTop, dusartMinorant x ≤ primeCount x := by
  obtain ⟨C, _, h⟩ := primeCounting_sub_liFromTwo_isBigO.exists_pos
  filter_upwards [h.bound, eventually_ge_atTop (32768 : ℝ), tendsto_log_atTop.eventually_ge_atTop C]
    with x hπ hx hC
  apply dusartMinorant_le_of_pnt_error hx hC
  have hx0 : 0 ≤ x := by linarith
  have hl := (log_pos (show 1 < x by linarith)).le
  simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx0 (pow_nonneg hl 4))] at hπ
  calc
    liFromTwo x - primeCount x = -(primeCount x - liFromTwo x) := by ring
    _ ≤ |primeCount x - liFromTwo x| := neg_le_abs _
    _ ≤ _ := hπ

/-- Concrete PNT constants give a concrete sufficient tail start. The count is inclusive. -/
theorem dusart_tail_of_pnt_error {B C : ℝ}
    (hπ : ∀ x ≥ B, liFromTwo x - primeCount x ≤ C * (x / (log x)^4))
    {x : ℝ} (hx : max 32768 (max B (exp C)) ≤ x) : dusartMinorant x ≤ primeCount x := by
  have hx' := (le_max_left ..).trans hx
  have hxB := (le_max_left B (exp C)).trans ((le_max_right ..).trans hx)
  have hxC := (le_max_right B (exp C)).trans ((le_max_right ..).trans hx)
  exact dusartMinorant_le_of_pnt_error hx' ((le_log_iff_exp_le (by linarith)).mpr hxC) (hπ x hxB)

/-! ## Finite verification with rational lower bounds for logarithms -/

private def logPrecision (m : ℕ) : ℕ := if m = 1423 then 512 else 32

/-- `log₂(m^q)` supplies a rational lower bound on `log m` after division by `q`. -/
private lemma dyadic_log_lower {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    (((m ^ q).log2 * 69314718 : ℕ) : ℝ) / ((100000000 * q : ℕ) : ℝ) ≤ log m := by
  let k := (m ^ q).log2
  have hpow : (2 : ℝ) ^ k ≤ (m : ℝ) ^ q := by
    exact_mod_cast Nat.log2_self_le (pow_ne_zero q hm.ne')
  have hlog := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hpow
  rw [log_pow] at hlog
  have h2 : (69314718 : ℝ) ≤ log 2 * 100000000 := by linarith [log_two_gt_d9]
  change ((k * 69314718 : ℕ) : ℝ) / _ ≤ _
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (k : ℝ) * 69314718 ≤ k * (log 2 * 100000000) := by gcongr
    _ = ((k : ℝ) * log 2) * 100000000 := by ring
    _ ≤ ((q : ℝ) * log m) * 100000000 := by gcongr
    _ = _ := by ring

private def endpointCheck (m c : ℕ) : Bool :=
  let q := logPrecision m
  let b := (m ^ q).log2 * 69314718
  let d := 100000000 * q
  decide (0 < b ∧ m * d * (b + d) ≤ c * b^2)

private lemma endpointCheck_sound {m c : ℕ} (hm : 0 < m) (hcheck : endpointCheck m c) :
    dusartMinorant (m : ℝ) ≤ c := by
  let q := logPrecision m
  let b := (m ^ q).log2 * 69314718
  let d := 100000000 * q
  have hq : 0 < q := by dsimp [q, logPrecision]; split <;> decide
  obtain ⟨hb, hnum⟩ : 0 < b ∧ m * d * (b + d) ≤ c * b^2 := of_decide_eq_true hcheck
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  let L := (b : ℝ) / d
  have hL : 0 < L := div_pos hb' hd
  have hlog : L ≤ log m := dyadic_log_lower hm hq
  calc
    dusartMinorant (m : ℝ) ≤ m / L + m / L^2 := by unfold dusartMinorant; gcongr
    _ = ((m : ℝ) * d * (b + d)) / (b : ℝ)^2 := by dsimp [L]; field_simp
    _ ≤ c := (div_le_iff₀ (pow_pos hb' 2)).mpr (by exact_mod_cast hnum)

/-- A small wheel avoids repeated trial division near the lower endpoint. -/
private def smallWheel : ℕ := 219060189739591200

private lemma dvd_smallWheel {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 42) : d ∣ smallWheel := by
  have hs : (List.range 42).all (fun i => smallWheel % (i+1) == 0) = true := by decide +kernel
  obtain ⟨j, rfl⟩ : ∃ j, d = j+1 := ⟨d-1, by omega⟩
  exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.all_eq_true.mp hs j (List.mem_range.mpr (by omega))))

private def primeTest (n : ℕ) : Bool :=
  if 42 < n ∧ n ≤ 1732 then n.gcd smallWheel == 1 else FiniteRace.fastPrime n

private lemma primeTest_spec {n : ℕ} (hn : n ≤ 3000000) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with hs
  · simp only [beq_iff_eq]
    change n.Coprime smallWheel ↔ n.Prime
    constructor
    · intro hc
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
      have hlim : n.minFac ≤ 42 := by
        by_contra! hbad
        have := Nat.pow_le_pow_left (show 43 ≤ n.minFac by omega) 2
        omega
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_smallWheel (Nat.minFac_pos n) hlim)
      rw [show n.gcd smallWheel = 1 from hc, Nat.dvd_one] at hdiv
      have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      omega
    · intro hp
      have hw : smallWheel ∣ Nat.factorial 42 := by decide +kernel
      exact hp.coprime_iff_not_dvd.mpr fun h => hs.1.not_ge (hp.dvd_factorial.mp (h.trans hw))
  · exact FiniteRace.fastPrime_spec hn

private def primeBit (n : ℕ) : ℕ := if primeTest n then 1 else 0

private lemma count_increment {n : ℕ} (hn : n ≤ 3000000) :
    Nat.primeCounting' (n+1) = Nat.primeCounting' n + primeBit n := by
  simp only [Nat.primeCounting', Nat.count_succ, primeBit, primeTest_spec hn]

/-- Exact mass of the half-open integer interval `[n,n+2^j)`. -/
private def blockMass (n : ℕ) : ℕ → ℕ
  | 0 => primeBit n
  | j+1 => blockMass n j + blockMass (n+2^j) j

private lemma blockMass_spec {n j : ℕ} (hn : n+2^j ≤ 3000001) :
    Nat.primeCounting' (n+2^j) = Nat.primeCounting' n + blockMass n j := by
  induction j generalizing n with
  | zero => simpa only [pow_zero, blockMass] using count_increment (n := n) (by rw [pow_zero] at hn; omega)
  | succ j ih =>
    have hj : 0 < 2^j := Nat.two_pow_pos j
    have he : n+2^(j+1) = (n+2^j)+2^j := by rw [pow_succ]; omega
    rw [he] at hn ⊢
    rw [ih hn, ih (n := n) (by omega), blockMass, Nat.add_assoc]

/-- A whole block is certified if its right-end minorant is below its left-end inclusive
count. Only blocks that fail this test need splitting. -/
private def covers (n c : ℕ) : ℕ → Bool
  | 0 => endpointCheck (n+1) (c+primeBit n)
  | j+1 => endpointCheck (n+2^(j+1)) (c+primeBit n) ||
      (covers n c j && covers (n+2^j) (c+blockMass n j) j)

private lemma cover_interval {n m c : ℕ} (h599 : 599 ≤ n) (hn : n ≤ 3000000)
    (hc : Nat.primeCounting' n = c) (hcheck : endpointCheck m (c+primeBit n))
    {x : ℝ} (hx : (n : ℝ) ≤ x) (hxm : x ≤ m) : dusartMinorant x ≤ primeCount x := by
  have hbase : (599 : ℝ) ≤ n := by exact_mod_cast h599
  have hm : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hcount : c + primeBit n = Nat.primeCounting n := hc ▸ (count_increment hn).symm
  calc
    dusartMinorant x ≤ dusartMinorant m := dusartMinorant_monoOn (hbase.trans hx) ((hbase.trans hx).trans hxm) hxm
    _ ≤ (c + primeBit n : ℕ) := endpointCheck_sound hm hcheck
    _ ≤ primeCount x := by
      rw [hcount, primeCount]
      exact_mod_cast Nat.monotone_primeCounting (Nat.le_floor hx)

private lemma covers_sound {n c j : ℕ} (h599 : 599 ≤ n) (hn : n+2^j ≤ 3000001)
    (hc : Nat.primeCounting' n = c) (h : covers n c j) {x : ℝ}
    (hx : (n : ℝ) ≤ x) (hx' : x ≤ (n+2^j : ℕ)) : dusartMinorant x ≤ primeCount x := by
  have hn' : n ≤ 3000000 := by have := Nat.two_pow_pos j; omega
  induction j generalizing n c with
  | zero => exact cover_interval h599 hn' hc h hx hx'
  | succ j ih =>
    have hj : 0 < 2^j := Nat.two_pow_pos j
    have he : n+2^(j+1) = (n+2^j)+2^j := by rw [pow_succ]; omega
    rw [he] at hn
    rcases Bool.or_eq_true_iff.mp h with hw | hsplit
    · exact cover_interval h599 hn' hc hw hx hx'
    · obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp hsplit
      rcases le_total x ((n+2^j : ℕ) : ℝ) with hmid | hmid
      · exact ih h599 (by omega) hc hleft hx hmid (by omega)
      · exact ih (by omega) hn (by rw [blockMass_spec (by omega), hc]) hright hmid (he ▸ hx')
          (by have := Nat.two_pow_pos j; omega)

private theorem count_before_599 : Nat.primeCounting' 599 = 108 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem checked_block : covers 599 108 17 = true := by decide +kernel

/-- Inclusive real-argument verification on the entire certified block, including prime jumps. -/
theorem dusartMinorant_le_primeCount_verified {x : ℝ} (hx : 599 ≤ x) (hx' : x ≤ 131671) :
    dusartMinorant x ≤ primeCount x := by
  exact covers_sound (n := 599) (j := 17) (c := 108) (by decide) (by decide)
    count_before_599 checked_block hx (hx'.trans_eq (by norm_num))

/-- The certified prefix and an overlapping quantitative PNT tail give the full input. -/
theorem dusartLower599_of_pnt_tail {B C : ℝ} (hB : B ≤ 131671) (hC : exp C ≤ 131671)
    (hπ : ∀ x ≥ B, liFromTwo x - primeCount x ≤ C * (x / (log x)^4)) : DusartLower599 := by
  intro x hx
  rcases le_total x 131671 with h | h
  · exact dusartMinorant_le_primeCount_verified hx h
  · exact dusart_tail_of_pnt_error hπ
      ((max_le (by norm_num : (32768 : ℝ) ≤ 131671) (max_le hB hC)).trans h)

/-! ## Abel summation with an explicit starting value -/

private abbrev cut : ℝ := 131671
private abbrev coeff : ℝ := 9 / 5

private lemma logTerm_deriv (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun v : ℝ => v / (log v)^(k+1))
      (1 / (log t)^(k+1) - ((k : ℝ)+1) / (log t)^(k+2)) t := by
  have ht0 := (zero_lt_one.trans ht).ne'
  have hl := (log_pos ht).ne'
  convert (hasDerivAt_id t).div ((hasDerivAt_log ht0).pow (k+1)) (pow_ne_zero _ hl) using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp

private lemma count_div_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => primeCount t / t) volume a b := by
  have hm : Monotone primeCount := fun _ _ h => by
    unfold primeCount
    exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono h)
  have hi : IntervalIntegrable primeCount volume a b := hm.intervalIntegrable
  rw [show (fun t => primeCount t / t) = (fun t => primeCount t * t⁻¹) by funext t; rw [div_eq_mul_inv]]
  apply hi.mul_continuousOn
  rw [uIcc_of_le hab]
  exact fun t ht => (continuousAt_inv₀ (ha.trans_le ht.1).ne').continuousWithinAt

private def basePrimitive (t : ℝ) := t / log t + 2 * (t / (log t)^2)
private def thetaPrimitive (t : ℝ) := t / (log t)^2 + coeff * (t / (log t)^3)

/-- The finite prime-count certificate pays the boundary term in Abel summation at 131671. -/
theorem theta_integral_at_cut :
    (131671 : ℝ) / (log 131671)^2 + (9/5 : ℝ) * (131671 / (log 131671)^3) ≤
      primeCount 131671 - Chebyshev.theta 131671 / log 131671 := by
  let f' := fun t : ℝ => 1/log t + 1/(log t)^2 - 4/(log t)^3
  have hd {t : ℝ} (ht : 1 < t) : HasDerivAt basePrimitive (f' t) t := by
    convert (logTerm_deriv 0 ht).add ((logTerm_deriv 1 ht).const_mul 2) using 1
    · funext v; simp [basePrimitive]
    · dsimp [f']; ring
  have hi : IntervalIntegrable f' volume 599 cut := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (599 : ℝ) ≤ cut)]
    intro t ht
    have hpos : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
    have ht0 := (zero_lt_one.trans hpos).ne'
    have hl := (log_pos hpos).ne'
    exact (show ContinuousAt f' t by dsimp [f']; fun_prop (disch := simp [hl])).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := basePrimitive) (f' := f')
    (a := 599) (b := cut) (fun t ht => hd (by rw [uIcc_of_le (by norm_num)] at ht; linarith [ht.1])) hi
  have hcompare := intervalIntegral.integral_mono_on (f := f') (g := fun t => primeCount t / t)
    (by norm_num : (599 : ℝ) ≤ cut) hi (count_div_intervalIntegrable (by norm_num) (by norm_num)) (by
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
      have ht0 := zero_lt_one.trans ht1
      have hl := log_pos ht1
      calc f' t ≤ 1/log t + 1/(log t)^2 := sub_le_self _ (by positivity)
           _ = dusartMinorant t / t := by unfold dusartMinorant; field_simp
           _ ≤ _ := div_le_div_of_nonneg_right (dusartMinorant_le_primeCount_verified ht.1 ht.2) ht0.le)
  rw [hint] at hcompare
  have hnonneg : 0 ≤ ∫ t in (2:ℝ)..599, primeCount t / t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact div_nonneg (Nat.cast_nonneg _) (by linarith [ht.1])
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (count_div_intervalIntegrable (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 599))
    (count_div_intervalIntegrable (by norm_num) (by norm_num : (599:ℝ) ≤ cut))
  have hlog599 : 6 ≤ log (599 : ℝ) := by
    have h := Real.le_log_of_pow_le (by norm_num : (0:ℝ) < 2) (show (2:ℝ)^9 ≤ 599 by norm_num)
    norm_num at h
    linarith [log_two_gt_d9]
  have hlogCut := log_pos (show 1 < cut by norm_num)
  have hupper : log cut ≤ 13 := by
    have h := log_le_log (by norm_num : 0 < cut) (show cut ≤ (2 : ℝ)^18 by norm_num)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have hbase : basePrimitive 599 ≤ (cut / (log cut)^2) / 5 := calc
    _ ≤ (599:ℝ)/6 + 2*(599/6^2) := by unfold basePrimitive; gcongr
    _ ≤ 150 := by norm_num
    _ ≤ (cut / (13:ℝ)^2) / 5 := by norm_num
    _ ≤ _ := by gcongr
  have hbudget : thetaPrimitive cut * log cut ≤ basePrimitive cut - basePrimitive 599 := calc
    _ = basePrimitive cut - (cut / (log cut)^2)/5 := by
      unfold thetaPrimitive basePrimitive coeff; field_simp; ring
    _ ≤ _ := sub_le_sub_left hbase _
  have hab := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral (show 2 ≤ cut by norm_num)
  change Chebyshev.theta cut = primeCount cut * log cut - ∫ t in (2:ℝ)..cut, primeCount t / t at hab
  change thetaPrimitive cut ≤ primeCount cut - Chebyshev.theta cut / log cut
  rw [hab, show primeCount cut - (primeCount cut * log cut - ∫ t in (2:ℝ)..cut, primeCount t / t) / log cut =
    (∫ t in (2:ℝ)..cut, primeCount t / t) / log cut by field_simp; ring, le_div_iff₀ hlogCut]
  linarith only [hbudget, hcompare, hsum, hnonneg]

/-- One explicit one-sided Chebyshev bound on the remaining half-line suffices for
Dusart's real-argument inequality starting at 599. -/
theorem dusartLower599_of_theta_lower
    (hθ : ∀ t : ℝ, 131671 ≤ t → t - (9/5 : ℝ) * (t / (log t)^2) ≤ Chebyshev.theta t) :
    DusartLower599 := by
  intro x hx
  rcases le_total x cut with hxc | hcx
  · exact dusartMinorant_le_primeCount_verified hx hxc
  let f := fun t : ℝ => Chebyshev.theta t / (t * (log t)^2)
  let g := fun t : ℝ => (1/(log t)^2 - 2/(log t)^3) + coeff * (1/(log t)^3 - 3/(log t)^4)
  have hd {t : ℝ} (ht : 1 < t) : HasDerivAt thetaPrimitive (g t) t := by
    convert (logTerm_deriv 1 ht).add ((logTerm_deriv 2 ht).const_mul coeff) using 1
    · funext v; norm_num [thetaPrimitive]
    · norm_num [g]
  have hi : IntervalIntegrable g volume cut x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcx]
    intro t ht
    have ht1 := lt_of_lt_of_le (show 1 < cut by norm_num) ht.1
    have ht0 := (zero_lt_one.trans ht1).ne'
    have hl := (log_pos ht1).ne'
    exact (show ContinuousAt g t by dsimp [g]; fun_prop (disch := simp [hl])).continuousWithinAt
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := thetaPrimitive) (f' := g)
    (fun t ht => hd (by rw [uIcc_of_le hcx] at ht; exact lt_of_lt_of_le (by norm_num : 1 < cut) ht.1)) hi
  have hi2 {u : ℝ} (hu : 2 ≤ u) : IntervalIntegrable f volume 2 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr (Chebyshev.integrableOn_theta_div_id_mul_log_sq u)
  have h2c : (2:ℝ) ≤ cut := by norm_num
  have h2x := h2c.trans hcx
  have hif : IntervalIntegrable f volume cut x := (hi2 h2x).mono_set (by
    rw [uIcc_of_le hcx, uIcc_of_le h2x]; exact Icc_subset_Icc_left h2c)
  have hcompare := intervalIntegral.integral_mono_on hcx hi hif (by
    intro t ht
    have ht1 := lt_of_lt_of_le (show 1 < cut by norm_num) ht.1
    have ht0 := zero_lt_one.trans ht1
    have hl := log_pos ht1
    calc g t ≤ (t - coeff*(t/(log t)^2))/(t*(log t)^2) := by
           apply sub_nonneg.mp
           rw [show (t - coeff*(t/(log t)^2))/(t*(log t)^2) - g t =
             (1/5:ℝ)/(log t)^3 + (18/5:ℝ)/(log t)^4 by dsimp [g, coeff]; field_simp; ring]
           positivity
         _ ≤ f t := div_le_div_of_nonneg_right (hθ t ht.1) (by positivity))
  rw [hg] at hcompare
  have hx1 := lt_of_lt_of_le (show 1 < cut by norm_num) hcx
  have hlx := log_pos hx1
  have hxθ := div_le_div_of_nonneg_right (hθ x hcx) hlx.le
  have hxcnt := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2x
  have hccnt := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2c
  change primeCount x = Chebyshev.theta x / log x + ∫ t in 2..x, f t at hxcnt
  change primeCount cut = Chebyshev.theta cut / log cut + ∫ t in 2..cut, f t at hccnt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi2 h2c) hif
  have hanchor : thetaPrimitive cut ≤ primeCount cut - Chebyshev.theta cut / log cut := theta_integral_at_cut
  calc dusartMinorant x = (x-coeff*(x/(log x)^2))/log x + thetaPrimitive x := by
         unfold dusartMinorant thetaPrimitive; field_simp; ring
       _ ≤ primeCount x := by linarith only [hxθ, hanchor, hcompare, hccnt, hxcnt, hsplit]

/-- Only the lower half of the `(3, 10, 32321)` theta table entry is needed,
restricted to the tail beyond the finite certificate. -/
theorem dusartLower599_of_theta_cubic
    (hθ : ∀ t : ℝ, 131671 ≤ t → t - 10 * (t / (log t)^3) ≤ Chebyshev.theta t) :
    DusartLower599 := by
  apply dusartLower599_of_theta_lower
  intro t ht
  have hl : 6 ≤ log t := by
    have h := Real.le_log_of_pow_le (by norm_num : (0:ℝ) < 2) (show (2:ℝ)^9 ≤ t by linarith)
    norm_num at h
    linarith [log_two_gt_d9]
  apply le_trans _ (hθ t ht)
  apply sub_le_sub_left
  calc 10 * (t / (log t)^3) ≤ ((9/5 : ℝ)*log t) * (t / (log t)^3) :=
         mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (pow_nonneg (by linarith) _))
       _ = _ := by
         have hp : 0 < log t := by linarith
         field_simp

/-! ## The range of the prime-square estimate in Lemma 2.1 -/

open Fujii.EffectiveAssembly (SquareLowerAt squareMean)
open Fujii.EffectiveSquares (squareArgument squareTangent)
open Fujii.CubeBounds (oddPrimeSquares)

/-- The two endpoints of the square-layer argument are independent of `a`. -/
private lemma squareArgument_window {a X u : ℝ} (ha : 0 < a) (hX : 0 < X)
    (hu : u ∈ Icc (exp (-(a*log X)/16)) (exp (a*log X/16))) :
    exp (15*log X/32) ≤ squareArgument a X u ∧ squareArgument a X u ≤ exp (17*log X/32) := by
  have hs := sqrt_pos_of_pos hX
  have he (k : ℝ) : squareArgument a X (exp (k*a*log X/16)) = exp ((16+k)*log X/32) := by
    rw [squareArgument, ← Real.exp_mul, ← exp_log hs, ← exp_add, log_sqrt hX.le]
    congr 1
    field_simp
    ring
  have hm {s t : ℝ} (hs' : 0 ≤ s) (hst : s ≤ t) : squareArgument a X s ≤ squareArgument a X t :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs' hst (by positivity)) (sqrt_nonneg X)
  constructor
  · have hl : squareArgument a X (exp (-(a*log X)/16)) = exp (15*log X/32) := by convert he (-1) using 1 <;> norm_num
    rw [← hl]; exact hm (exp_pos _).le hu.1
  · have hr : squareArgument a X (exp (a*log X/16)) = exp (17*log X/32) := by convert he 1 using 1 <;> norm_num
    rw [← hr]; exact hm ((exp_pos _).le.trans hu.1) hu.2

/-- Pointwise comparison of the tangent with the smooth minorant. -/
private lemma tangent_at_prime_argument {a X u : ℝ} (hX : 1 < X) (hu : 0 < u)
    (ht : 1 < squareArgument a X u) :
    sqrt X / (log X)^2 * squareTangent (1/(2*a)) (log X) u ≤
      exp (-u)*dusartMinorant (squareArgument a X u)/2 := by
  let s := 1/(2*a)
  let y := log X
  let t := squareArgument a X u
  have hy := log_pos hX
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : log t = y/2 + s*log u := by
    dsimp [t, squareArgument, s, y]
    rw [log_mul (sqrt_pos_of_pos (zero_lt_one.trans hX)).ne' (rpow_pos_of_pos hu _).ne', log_sqrt (zero_lt_one.trans hX).le, log_rpow hu]
  have hcomp {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
      (1/b - (d-b)/b^2) + (1/b^2 - 2*(d-b)/b^3) ≤ 1/d + 1/d^2 := by
    apply add_le_add
    · field_simp; nlinarith only [sq_nonneg (d-b)]
    · field_simp; nlinarith only [mul_nonneg (sq_nonneg (d-b)) (show 0 ≤ 2*d+b by linarith)]
  calc _ = (exp (-u)*t/2) * ((1/(y/2) - (log t-y/2)/(y/2)^2) + (1/(y/2)^2 - 2*(log t-y/2)/(y/2)^3)) := by
         rw [hlog]
         change sqrt X / y^2 * (exp (-u) * u^s * (y+2-(2+8/y)*s*log u)) = (exp (-u)*(sqrt X*u^s)/2) * _
         have hy' : 0 < y := hy
         field_simp; ring
       _ ≤ (exp (-u)*t/2)*(1/log t + 1/(log t)^2) := mul_le_mul_of_nonneg_left
         (hcomp (show 0 < y/2 by dsimp [y]; positivity) (log_pos ht)) (by positivity)
       _ = _ := by change _ = exp (-u)*(t/log t + t/(log t)^2)/2; ring

/-- The effective square bound needs the prime-count inequality only on the range of
arguments attained by its central window. -/
theorem squareLowerAt_of_window {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X)
    (hπ : ∀ t : ℝ, exp (15*log X/32) ≤ t → t ≤ exp (17*log X/32) → dusartMinorant t ≤ primeCount t) :
    SquareLowerAt a X := by
  let y := log X
  let L := exp (-(a*y)/16)
  let U := exp (a*y/16)
  let c := sqrt X / y^2
  let f := squareTangent (1/(2*a)) y
  have ha0 : 0 < a := by linarith
  have hXp : 0 < X := (show (0:ℝ) < 10^6 by norm_num).trans_le hX
  have hX1 : 1 < X := (show (1:ℝ) < 10^6 by norm_num).trans_le hX
  have hc : 0 ≤ c := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  have hy : log ((10:ℝ)^6) ≤ y := log_le_log (by norm_num) hX
  have hlpos : 0 < L := exp_pos _
  have hf : IntegrableOn f (Icc L U) := by
    apply ContinuousOn.integrableOn_Icc
    intro u hu
    have hupos := hlpos.trans_le hu.1
    have hu' := hupos.ne'
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun v : ℝ => exp (-v) * v^(1/(2*a)) * (y+2 - (2+8/y)*(1/(2*a))*log v)) u
    fun_prop (disch := positivity)
  obtain ⟨hi, hb⟩ := Fujii.EffectiveSquares.primeCount_square_window (L := L) (U := U)
    (by linarith : 1 ≤ a) hXp hlpos.le
  have hcmp : (∫ u in Icc L U, c*f u) ≤
      ∫ u in Icc L U, (1/2:ℝ)*(exp (-u)*primeCount (squareArgument a X u)) := by
    apply setIntegral_mono_on (hf.const_mul _) (hi.const_mul _) measurableSet_Icc
    intro u hu
    have hw := squareArgument_window ha0 hXp hu
    have h599 := (Fujii.LargeScaleArithmetic.square_cutoff_gt_599 hy).trans_le hw.1
    have ht : 1 < squareArgument a X u := (show (1:ℝ) < 599 by norm_num).trans h599
    calc c*f u ≤ exp (-u)*dusartMinorant (squareArgument a X u)/2 :=
           tangent_at_prime_argument hX1 (hlpos.trans_le hu.1) ht
         _ ≤ exp (-u)*primeCount (squareArgument a X u)/2 := by
           gcongr; exact hπ _ hw.1 hw.2
         _ = _ := by ring
  rw [integral_const_mul, integral_const_mul] at hcmp
  have hwin := Fujii.EffectiveSquares.square_tangent_window ha hy
  have hmain := mul_le_mul_of_nonneg_left hwin.le hc
  change c*((y+2)*squareMean a - 0.003) - 1/2 ≤ oddPrimeSquares a X / 2
  change c*((y+2)*squareMean a - 0.003) ≤ c*∫ u in Icc L U, f u at hmain
  linarith only [hmain, hcmp, hb]

/-- Unconditional for every order in the paper as long as its entire prime window lies
inside the finite certificate. -/
theorem squareLowerAt_verified {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X)
    (hu : exp (17*log X/32) ≤ 131671) : SquareLowerAt a X := by
  apply squareLowerAt_of_window ha hX
  intro t hl hr
  exact dusartMinorant_le_primeCount_verified
    ((Fujii.LargeScaleArithmetic.square_cutoff_gt_599 (log_le_log (by norm_num) hX)).le.trans hl) (hr.trans hu)

/-- A rationally specified closed range of scales for the exact square estimate. -/
theorem squareLowerAt_up_to_two_pow_32 {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X)
    (hX' : X ≤ (2:ℝ)^32) : SquareLowerAt a X := by
  apply squareLowerAt_verified ha hX
  have hxpos : 0 < X := (by norm_num : (0:ℝ) < 10^6).trans_le hX
  have h0 := log_le_log hxpos hX'
  rw [log_pow] at h0
  have h1 : 17 * log X / 32 ≤ log ((2:ℝ)^17) := by rw [log_pow]; norm_num at h0 ⊢; linarith
  exact (exp_le_exp.mpr h1).trans ((exp_log (by norm_num : (0:ℝ)<2^17)).le.trans (by norm_num))

/-- The unconditional PNT tail yields one large-scale threshold uniform in all `a ≥ 10`. -/
theorem eventually_squareLowerAt : ∀ᶠ X : ℝ in atTop, ∀ a : ℝ, 10 ≤ a → SquareLowerAt a X := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 eventually_dusartMinorant_le_primeCount
  let b := max 1 B
  filter_upwards [eventually_ge_atTop ((10:ℝ)^6), eventually_ge_atTop (exp ((32/15:ℝ)*log b))] with X hX hcut
  intro a ha
  apply squareLowerAt_of_window ha hX
  intro t hl _
  apply hB
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  have hXp : 0 < X := (by norm_num : (0:ℝ)<10^6).trans_le hX
  have hlog := (Real.le_log_iff_exp_le hXp).2 hcut
  have hpow := Real.exp_le_exp.mpr (show log b ≤ 15*log X/32 by linarith)
  rw [exp_log hb] at hpow
  exact (le_max_right 1 B).trans (hpow.trans hl)

end Fujii.DusartBound
