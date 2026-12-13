import Fujii.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-! The integer prime race and a kernel-reducible primality test on the
finite interval used on page 8. The wheel is a common multiple of 1,…,1732
and divides 1732!, both of which are checked in Lean. -/
namespace Fujii
namespace FiniteRace

private def wheel : ℕ := 2153953061734645058997800559842582320119368037223572479692622391252235477063111815011213088633324374984892751565414547629666687565735656985823982315192754984030327280552225157154567270113696816757102816543036324757518967865393545350834568058445596551901459663138830008607258429269868569545922555655938854919538189809666602978129826111396844874615503841345699446736862149162972468058349316074573443039077775643737657281052038782346684427450048334008770149875279965487511827586582847932243663969431625603093732619776440083812585997695359515881653098675722538950637289265499858473289759839760657150981463709128623152847858990704125793111742073739972496582405000865963614368058269495751666086773096986831086173265970754275314925059305948666664365340083840000

set_option maxRecDepth 65536 in
private theorem wheel_dvd_factorial : wheel ∣ Nat.factorial 1732 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem dvd_wheel {d : ℕ} (hd : 1 ≤ d) (h : d ≤ 1732) : d ∣ wheel := by
  have hcheck : (List.range 1732).all (fun j => wheel % (j+1) == 0) = true := by decide +kernel
  obtain ⟨j, rfl⟩ : ∃ j, d = j+1 := ⟨d-1, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  exact of_decide_eq_true (List.all_eq_true.mp hcheck j (List.mem_range.mpr (by omega)))

/-- Fast exact test used by the certificate. Its validity is bounded by `fastPrime_spec`. -/
def fastPrime (n : ℕ) : Bool :=
  if n ≤ 1732 then decide n.Prime else n.gcd wheel == 1

theorem fastPrime_spec {n : ℕ} (hn : n ≤ 3000000) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  split_ifs with hs
  · simp
  · simp only [beq_iff_eq]
    change n.Coprime wheel ↔ n.Prime
    constructor
    · intro hc
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
      have hlim : n.minFac ≤ 1732 := by
        by_contra! hbad
        have h' : 1733 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hbad 2
        omega
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_wheel (Nat.minFac_pos n) hlim)
      rw [show n.gcd wheel = 1 from hc, Nat.dvd_one] at hdiv
      have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      omega
    · intro hp
      apply hp.coprime_iff_not_dvd.mpr
      exact fun h => hs (hp.dvd_factorial.mp (h.trans wheel_dvd_factorial))

/-- Increment of π(n;4,3) − π(n;4,1) at the integer n. -/
def step (n : ℕ) : ℤ :=
  if n.Prime then (if n % 4 = 3 then 1 else if n % 4 = 1 then -1 else 0) else 0

def fastStep (n : ℕ) : ℤ :=
  if n % 2 == 0 then 0 else if fastPrime n then (if n % 4 == 3 then 1 else -1) else 0

theorem fastStep_spec {n : ℕ} (hn : n ≤ 3000000) : fastStep n = step n := by
  simp only [fastStep, step, beq_iff_eq, fastPrime_spec hn]
  split_ifs <;> first | rfl | omega

/-- Difference of the two counts strictly below the cut. -/
def before (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, step k

/-- At an integer the prime at that integer has already been counted. -/
def delta (n : ℕ) : ℤ := before (n+1)

@[simp] theorem before_zero : before 0 = 0 := by simp [before]
theorem before_succ (n : ℕ) : before (n+1) = before n + step n := Finset.sum_range_succ ..

theorem step_cast (n : ℕ) : (step n : ℝ) = -Fujii.primeCoeff n := by
  rcases le_or_gt n 2 with hn | hn
  · interval_cases n <;> norm_num [step, Fujii.primeCoeff]
  · simp only [step, Fujii.primeCoeff, hn, and_true, ZMod.χ₄_nat_eq_if_mod_four]
    by_cases hp : n.Prime
    · have hodd := hp.odd_of_ne_two (by omega)
      have hm : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k,hk⟩ := hodd; omega
      have h2 : n % 2 ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
      rcases hm with hm | hm <;> simp [hp, hm, h2]
    · simp [hp]

end FiniteRace
end Fujii
