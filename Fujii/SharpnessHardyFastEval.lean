import Fujii.SharpnessHardySignsEval

/-! Exact evaluation of the Hardy endpoint recurrence, forcing each integer coordinate
before its next uses. The identities hold for arbitrary input integers and node lists. -/

open Fujii.SharpnessHardySigns
namespace Fujii.SharpnessHardyFast

/-- The `Nat` cases force the magnitude through kernel reduction before duplication. -/
def withNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

def withInt {α : Type} (x : Int) (f : Int → α) : α :=
  match x with
  | .ofNat n => withNat n fun k => f (.ofNat k)
  | .negSucc n => withNat n fun k => f (.negSucc k)

theorem withNat_eq {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by
  cases n <;> rfl

theorem withInt_eq {α : Type} (x : Int) (f : Int → α) : withInt x f = f x := by
  cases x <;> simp only [withInt, withNat_eq]

/-- Materialize both coordinates before applying the continuation. -/
def withGaussian {α : Type} (z : Gaussian) (f : Gaussian → α) : α :=
  withInt z.1 fun x => withInt z.2 fun y => f (x,y)

theorem withGaussian_eq {α : Type} (z : Gaussian) (f : Gaussian → α) :
    withGaussian z f = f z := by simp only [withGaussian, withInt_eq]

def strictSeries (a : Gaussian) (d S : ℤ) : ℕ → Gaussian × Gaussian
  | 0 => ((S,0),(0,0))
  | j+1 =>
    let prev := strictSeries a d S j
    withGaussian (mulDiv a prev.1 (d*(j+1:ℕ))) fun term =>
    withGaussian (plus prev.2 prev.1) fun sum => (term,sum)

def strictSquares (S : ℤ) (v : Gaussian) : ℕ → Gaussian
  | 0 => v
  | k+1 =>
    let prev := strictSquares S v k
    withGaussian (mulDiv prev prev S) id

theorem strictSeries_eq (a : Gaussian) (d S : ℤ) (j : ℕ) :
    strictSeries a d S j = series a d S j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [strictSeries, series, withGaussian_eq, ih]

theorem strictSquares_eq (S : ℤ) (v : Gaussian) (n : ℕ) : strictSquares S v n = squares S v n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [strictSquares, squares, withGaussian_eq, ih, id_eq]

def power (c : Params) (p d q : ℤ) : Gaussian :=
  withGaussian (-d*q,-2*p*q) fun a => withInt c.scale fun S =>
  withInt (2*d*S * (2^c.powerSquares:ℕ)) fun denom =>
  strictSquares S (strictSeries a denom S c.powerTerms).2 c.powerSquares

theorem power_eq (c : Params) (p d q : ℤ) : power c p d q = powerAt c p d q := by
  simp only [power, powerAt, integerExp, reducedExp, withInt_eq, withGaussian_eq,
    strictSquares_eq, strictSeries_eq]

def subtotal (c : Params) (p d : ℤ) : ℕ → List Node → Gaussian
  | _, [] => (0,0)
  | n, z::zs =>
    let v := power c p d z.q
    let w := if n%2 = 0 then z.weight else -z.weight
    withGaussian (plus (scaleGaussian w v) (subtotal c p d (n+1) zs)) id

def sumAt (c : Params) (p d : ℤ) := sweep fun n v => scaleGaussian v.weight (signedAt c p d n v)

theorem subtotal_eq (c : Params) (p d : ℤ) (n : ℕ) (ns : List Node) :
    subtotal c p d n ns = sumAt c p d n ns := by
  induction ns generalizing n with
  | nil => rfl
  | cons v vs ih =>
    change withGaussian _ id = plus _ (sumAt c p d (n+1) vs)
    rw [withGaussian_eq, id_eq, ih (n+1), power_eq]
    congr 1
    simp only [signedAt, scaleGaussian]
    split <;> simp

/-- Reassemble independently verified, indexed subtotals in their original order. -/
theorem sumAt_append (c : Params) (p d : ℤ) (n : ℕ) (l r : List Node) :
    sumAt c p d n (l ++ r) = plus (sumAt c p d n l) (sumAt c p d (n+l.length) r) := by
  induction l generalizing n with
  | nil => simp [sumAt, sweep, plus]
  | cons v vs ih =>
    change plus _ (sumAt c p d (n+1) (vs ++ r)) = plus (plus _ (sumAt c p d (n+1) vs)) _
    rw [ih]
    simp only [List.length_cons, Nat.add_right_comm n 1, Nat.add_assoc,
      plus, Int.add_assoc]

end Fujii.SharpnessHardyFast
