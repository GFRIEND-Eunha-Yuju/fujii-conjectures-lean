import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Integer arithmetic used by the Euler integral and common-phase certificates. -/
open Finset Real
namespace Fujii.SharpnessFine.PairBounds

/-- Executable integer sum with the same indexing as `Finset.range`. -/
def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => isum f n + f n

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ range n, f i := by
  induction n with | zero => simp [isum] | succ n ih => simp [isum, ih, sum_range_succ]

/-- Each integer division in the certificate rounds down, also for negative numerators. -/
theorem ediv_error (u : ℤ) {v : ℤ} (hv : 0 < v) : |(u:ℝ)/v - ((u/v:ℤ):ℝ)| ≤ 1 := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have he : ((u%v:ℤ):ℝ) + (v:ℝ) * ((u/v:ℤ):ℝ) = u := by exact_mod_cast Int.emod_add_mul_ediv u v
  have h₀ : (0:ℝ) ≤ ((u%v:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg u hv.ne'
  have h₁ : ((u%v:ℤ):ℝ) ≤ v := by exact_mod_cast (Int.emod_lt_of_pos u hv).le
  rw [abs_sub_le_iff]; constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hv']; linarith only [he,h₁]
  · have hl : ((u/v:ℤ):ℝ) ≤ (u:ℝ)/v := (le_div_iff₀ hv').mpr (by linarith only [he,h₀])
    linarith

/-- Convert a rounded column sum into an enclosure for the real sum. -/
theorem isum_error {f : ℕ → ℤ} {g : ℕ → ℝ} {S : ℝ} (_hS : 0 < S) (n : ℕ)
    (h : ∀ k, |g k - (f k:ℝ)/S| ≤ 1/S) :
    |(∑ i ∈ range n, g i) - (isum f n:ℝ)/S| ≤ n/S := by
  rw [isum_eq, Int.cast_sum, sum_div, ← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ ↦ h k).trans_eq (by simp; ring))

/-- Series terms for `arctan (1/q)` at integer scale `S`. -/
def atanColumn (q S : ℤ) (k : ℕ) : ℤ := ((-1)^k * S) / (q^(2*k+1) * (2*k+1))

private theorem atan_rounded {q S : ℤ} (hq : 1 < q) (hS : 0 < S) (m : ℕ) :
    |Real.arctan (1/(q:ℝ)) - (isum (atanColumn q S) (2*m):ℝ)/S| ≤
    1/(q:ℝ)^(4*m+1) + (2*m:ℕ)/S := by
  let f (k : ℕ) := (1/(q:ℝ))^(2*k+1) / (2*k+1)
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hu : 1/(q:ℝ) < 1 := (div_lt_one hq0).mpr hq'
  have hx : ‖1/(q:ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hm : Antitone f := by
    intro i j hij; dsimp [f]
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) hu.le (by omega)) (by positivity)
    exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have hs := (Real.hasSum_arctan hx).tendsto_sum_nat
  simp only [mul_div_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hs
  have hl := hm.alternating_series_le_tendsto hs m
  have hh := hm.tendsto_le_alternating_series hs m
  rw [sum_range_succ] at hh
  have he : |Real.arctan (1/(q:ℝ)) - ∑ i ∈ range (2*m), (-1:ℝ)^i * f i| ≤ 1/(q:ℝ)^(4*m+1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    have h2 : (-1:ℝ)^(2*m) = 1 := by simp
    rw [h2, one_mul] at hh
    have hf : f (2*m) ≤ 1/(q:ℝ)^(4*m+1) := by
      dsimp [f]; rw [one_div_pow, show 2*(2*m)+1 = 4*m+1 by ring]
      exact div_le_self (by positivity) (by have := Nat.cast_nonneg (α:=ℝ) m; push_cast; linarith)
    linarith only [hh,hf]
  have hd (k : ℕ) : |(-1:ℝ)^k * f k - (atanColumn q S k : ℝ)/S| ≤ 1/(S:ℝ) := by
    have hb : 0 < q^(2*k+1) * (2*(k:ℤ)+1) := by positivity
    have h := ediv_error ((-1)^k*S) hb
    have heq : (-1:ℝ)^k * f k = ((((-1:ℤ)^k*S:ℤ):ℝ) / ((q^(2*k+1)*(2*(k:ℤ)+1):ℤ):ℝ)) / S := by
      dsimp [f]; push_cast; rw [one_div_pow]; field_simp
    rw [heq, atanColumn, ← sub_div, abs_div, abs_of_pos hS']
    exact div_le_div_of_nonneg_right h hS'.le
  exact (abs_sub_le _ _ _).trans (add_le_add he (isum_error hS' (2*m) hd))

/-- Machin's formula evaluated at a dyadic denominator with guard bits. -/
def piScale : ℤ := 2^2640
def machinNumerator : ℤ := 16 * isum (atanColumn 5 piScale) 600 - 4 * isum (atanColumn 239 piScale) 200
def piNumerator : ℤ := 1645653605440803812202539508925109775353752724191940701643389119608721863706813791043707719531824171192704491927062654647217284835497515488882731231133793291860991920298274582199055722907411359278563771959176979813199363550125041729469648221223561244017245604058412757622585237164945585266124545187033546442272781380601287188921300105135598403248123109491673694319486137339185840335388020179229761893455219565568830762552955465734563714184304705269721488072364865552048632925871183382376526412360485788407460894310383807509574732453046533563828602714417801723866762896323098530215507783943735879611497375085412607465304016916078131620563952446472405838980629951307639500122863669780402596074069845501530509077028228813845586246216319675793851849739011677796515134117990104065435333676334346067580
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem machin_checked : machinNumerator = piNumerator := by decide +kernel

set_option exponentiation.threshold 4096 in
/-- More than 2600 verified bits for reducing all phases at the shared 2516-bit scale. -/
theorem pi_enclosure : |Real.pi - (piNumerator:ℝ)/piScale| ≤ 1/2^2620 := by
  have hS : 0 < piScale := by decide +kernel
  have h := atan_rounded (q:=5) (by decide) hS 300
  have h' := atan_rounded (q:=239) (by decide) hS 100
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [← machin_checked, machinNumerator]; push_cast
  rw [abs_sub_le_iff] at h h' ⊢
  simp only [one_div] at h h'
  dsimp only [piScale] at h h' ⊢
  push_cast at h h' ⊢
  norm_num1 at h h' hm ⊢
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2,hm]

end Fujii.SharpnessFine.PairBounds
