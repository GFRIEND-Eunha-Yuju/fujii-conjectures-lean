import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Five real Hadamard rows give a rational majorant for the `1/5` spectral weight.
The polynomial comparison covers the entire positive half-line. The integer
coefficients are checked by a real polynomial identity and exact Horner bounds. -/
noncomputable section
namespace Fujii

/-- The critical-line Poisson kernel at a real displacement `b`. -/
def fifthRow (b t : ℝ) : ℝ := b / (b^2 + t^2)

/-- The five rows are evaluated at the beta arguments `1, 5, 15, 25, 29`. -/
def fifthMajorant (t : ℝ) : ℝ :=
  0.904 * fifthRow (1/2) t + 3.184 * fifthRow (9/2) t - 2.548 * fifthRow (29/2) t +
  2.176 * fifthRow (49/2) t - 1.091 * fifthRow (57/2) t

namespace FifthSpectralCertificate

private def denominator (t : ℝ) :=
  ((1/2)^2+t^2)*((9/2)^2+t^2)*((29/2)^2+t^2)*((49/2)^2+t^2)*((57/2)^2+t^2)

private def numerator (t : ℝ) :=
  635122476967041/512000 + (40379869574427/32000)*t^2 - (26973178401/16000)*t^4 +
    (1638159/2000)*t^6 + (21/400)*t^8

private lemma clear_rows (t : ℝ) : denominator t * fifthMajorant t = numerator t := by
  unfold denominator fifthMajorant fifthRow numerator
  field_simp
  ring

private def taylor10 (t : ℝ) := ∑ j ∈ Finset.range 11, (0.314*t)^j / (j.factorial : ℝ)

-- Coefficients in ascending degree, for the variable x = 4t.
private def coeffs : List ℤ := [
  111073620506700271111372800000000000000000000000000000000,
  15809161626632224583870054400000000000000000000000000000,
  -9476663745270582829729500364800000000000000000000000000,
  1021352858228306319705282340454400000000000000000000000,
  -41928051846808821171752806868582400000000000000000000,
  953373513321238939191330434883256320000000000000000,
  -17685756936211789103344738067877396480000000000000,
  235150984361112856519330408743672053760000000000,
  -1786737578284799777190348319131357972480000000,
  22799069951894906853214106022573537684480000,
  -3265682927204367513023437575355041176832,
  914415710689738602343421646941250560000,
  3875132444162900555528282481320816896,
  -211938510465048440354663038668160000,
  -1414598008341694261926213397545056,
  10601030173194398337524710720000,
  84148332749900960680088979152,
  40569056883615165469900000,
  318467096536379048938715]

private def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: p => a + x * horner x p

private lemma coeffs_identity (t : ℝ) : horner (4*t) coeffs =
    162349763788800000000000000000000000000000000000 *
      (numerator t * taylor10 t - 1.072 * denominator t) := by
  norm_num [coeffs, horner, taylor10, numerator, denominator, Finset.sum_range_succ,
    Nat.factorial_succ]
  ring

-- a + (c+x) p(x). Translating by an integer preserves integral coefficients.
private def linear (a c : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: p => (a+c*b) :: linear b c p

private lemma horner_linear (a c : ℤ) (p : List ℤ) (x : ℝ) :
    horner x (linear a c p) = a + (c+x)*horner x p := by
  induction p generalizing a with
  | nil => simp [linear, horner]
  | cons b p ih => simp only [linear, horner, ih, Int.cast_add, Int.cast_mul]; ring

private def translate (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => linear a c (translate c p)

private lemma horner_translate (c : ℤ) (p : List ℤ) (x : ℝ) :
    horner x (translate c p) = horner (c+x) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [translate, horner_linear, horner, ih]

-- At a Horner step with x ∈ [0,w], a lower enclosure b becomes a + min(0,w*b).
private def lower (w : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + min 0 (w * lower w p)

private lemma lower_le {w : ℤ} {x : ℝ} (hx : 0 ≤ x) (hxw : x ≤ w) (p : List ℤ) :
    (lower w p : ℝ) ≤ horner x p := by
  induction p with
  | nil => simp [lower, horner]
  | cons a p ih =>
    simp only [lower, horner, Int.cast_add, Int.cast_min, Int.cast_zero, Int.cast_mul,
      add_le_add_iff_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hx)
    rcases le_total 0 (lower w p : ℝ) with h | h
    · exact (min_le_left _ _).trans (mul_nonneg hx h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxw h)

private lemma horner_nonneg {x : ℝ} (hx : 0 ≤ x) (p : List ℤ) (h : ∀ a ∈ p, 0 ≤ a) :
    0 ≤ horner x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    exact add_nonneg (by exact_mod_cast h a (by simp))
      (mul_nonneg hx (ih (fun b hb ↦ h b (by simp [hb]))))

private lemma on_interval (l w : ℤ) (h : 0 ≤ lower w (translate l coeffs))
    {x : ℝ} (hl : l ≤ x) (hu : x ≤ (l : ℝ)+w) : 0 ≤ horner x coeffs := by
  have hb := lower_le (sub_nonneg.mpr hl) (by linarith : x-l ≤ (w:ℝ)) (translate l coeffs)
  rw [horner_translate, add_sub_cancel] at hb
  exact (show 0 ≤ (lower w (translate l coeffs) : ℝ) by exact_mod_cast h).trans hb

set_option maxRecDepth 6000 in
private theorem certificate_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ horner x coeffs := by
  by_cases h₁ : x ≤ 4
  · apply on_interval 0 4 (by decide) <;> norm_num at * <;> assumption
  by_cases h₂ : x ≤ 7
  · apply on_interval 4 3 (by decide) <;> norm_num <;> linarith
  by_cases h₃ : x ≤ 8
  · apply on_interval 7 1 (by decide) <;> norm_num <;> linarith
  by_cases h₄ : x ≤ 9
  · apply on_interval 8 1 (by decide) <;> norm_num <;> linarith
  by_cases h₅ : x ≤ 10
  · apply on_interval 9 1 (by decide) <;> norm_num <;> linarith
  by_cases h₆ : x ≤ 26
  · apply on_interval 10 16 (by decide) <;> norm_num <;> linarith
  by_cases h₇ : x ≤ 37
  · apply on_interval 26 11 (by decide) <;> norm_num <;> linarith
  by_cases h₈ : x ≤ 131
  · apply on_interval 37 94 (by decide) <;> norm_num <;> linarith
  have hp : ∀ a ∈ translate 131 coeffs, 0 ≤ a := by decide
  have hb := horner_nonneg (x := x-131) (by linarith) _ hp
  simpa only [horner_translate, Int.cast_ofNat, add_sub_cancel] using hb

end FifthSpectralCertificate
open FifthSpectralCertificate

/-- Global exponential comparison, with exact rational coefficients on every row. -/
theorem fifth_exp_le_majorant {t : ℝ} (ht : 0 ≤ t) :
    1.072 / Real.exp (0.314*t) ≤ fifthMajorant t := by
  have hp := certificate_nonneg (x := 4*t) (by positivity)
  rw [coeffs_identity] at hp
  have hdiff := nonneg_of_mul_nonneg_right hp (by norm_num)
  have hd : 0 < denominator t := by unfold denominator; positivity
  rw [← clear_rows] at hdiff
  have htm : 1.072 ≤ fifthMajorant t * taylor10 t := by
    apply le_of_mul_le_mul_left (a := denominator t) _ hd
    linarith only [show 1.072 * denominator t ≤ denominator t * fifthMajorant t * taylor10 t
      from sub_nonneg.mp hdiff, mul_assoc (denominator t) (fifthMajorant t) (taylor10 t),
      mul_comm 1.072 (denominator t)]
  have htay : 0 ≤ taylor10 t := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hm : 0 ≤ fifthMajorant t := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h.le htay, htm]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  exact htm.trans (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.314*t) 11) hm)

end Fujii
