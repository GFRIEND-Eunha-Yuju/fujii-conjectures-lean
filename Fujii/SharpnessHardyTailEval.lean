import Fujii.SharpnessHardyFastEval

/-! A tail-recursive evaluator for the same fixed-point recurrence.  The continuations
eliminate both integer coordinates before the recursive call.  Its output is proved
equal to the reference evaluator for every input. -/

open Fujii.SharpnessHardySigns
namespace Fujii.SharpnessHardyFast

def taylorLoop (a : Gaussian) (d : ℤ) : ℕ → ℕ → Gaussian → Gaussian → Gaussian
  | 0, _, _, w => w
  | n+1, i, v, w => withGaussian (mulDiv a v (d*(i+1:ℕ))) fun u =>
      withGaussian (plus w v) fun z => taylorLoop a d n (i+1) u z

private theorem taylorLoop_eq (a : Gaussian) (d S : ℤ) (n i : ℕ) :
    taylorLoop a d n i (series a d S i).1 (series a d S i).2 = (series a d S (i+n)).2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [taylorLoop, withGaussian_eq, withGaussian_eq, show i+(n+1)=i+1+n by omega]
    exact ih (i+1)

def squareLoop (S : ℤ) : ℕ → Gaussian → Gaussian
  | 0, v => v
  | n+1, v => withGaussian (mulDiv v v S) (squareLoop S n)

private theorem squareLoop_eq (S : ℤ) (v : Gaussian) (n i : ℕ) :
    squareLoop S n (squares S v i) = squares S v (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [squareLoop, withGaussian_eq, show i+(n+1)=i+1+n by omega]
    exact ih (i+1)

def powerTail (c : Params) (p d q : ℤ) : Gaussian :=
  withGaussian (-d*q,-2*p*q) fun a => withInt c.scale fun S =>
  withInt (2*d*S * (2^c.powerSquares:ℕ)) fun denom =>
  withGaussian (taylorLoop a denom c.powerTerms 0 (S,0) (0,0)) (squareLoop S c.powerSquares)

theorem powerTail_eq (c : Params) (p d q : ℤ) : powerTail c p d q = powerAt c p d q := by
  simp only [powerTail, powerAt, integerExp, reducedExp, withGaussian_eq, withInt_eq]
  rw [show taylorLoop (-d*q, -2*p*q) (2*d*c.scale*(2^c.powerSquares:ℕ)) c.powerTerms 0
      (c.scale,0) (0,0) = _ from taylorLoop_eq _ _ _ _ 0]
  rw [Nat.zero_add]
  let v := (series (-d*q, -2*p*q) (2*d*c.scale*(2^c.powerSquares:ℕ)) c.scale c.powerTerms).2
  have h := squareLoop_eq c.scale v c.powerSquares 0
  rw [Nat.zero_add] at h
  change squareLoop c.scale c.powerSquares v = squares c.scale v c.powerSquares at h
  exact h

def subtotalTailLoop (c : Params) (p d : ℤ) : ℕ → Gaussian → List Node → Gaussian
  | _, acc, [] => acc
  | n, acc, z :: zs =>
    withGaussian (powerTail c p d z.q) fun v =>
    let w := if n%2 = 0 then z.weight else -z.weight
    withGaussian (plus acc (scaleGaussian w v)) fun b => subtotalTailLoop c p d (n+1) b zs

private theorem subtotalTailLoop_eq (c : Params) (p d : ℤ) (n : ℕ) (acc : Gaussian) (ns : List Node) :
    subtotalTailLoop c p d n acc ns = plus acc (sumAt c p d n ns) := by
  induction ns generalizing n acc with
  | nil => simp [subtotalTailLoop, sumAt, sweep, plus]
  | cons v vs ih =>
    rw [subtotalTailLoop, withGaussian_eq, withGaussian_eq, ih, powerTail_eq]
    change plus (plus acc (scaleGaussian (if n % 2 = 0 then v.weight else -v.weight) _)) _ =
      plus acc (plus (scaleGaussian v.weight (signedAt c p d n v)) _)
    rw [show ∀ a b c : Gaussian, plus (plus a b) c = plus a (plus b c) from
      fun _ _ _ => Prod.ext (Int.add_assoc ..) (Int.add_assoc ..)]
    congr 2
    simp only [signedAt, scaleGaussian]
    split <;> simp

def subtotalTail (c : Params) (p d : ℤ) (n : ℕ) (ns : List Node) : Gaussian :=
  subtotalTailLoop c p d n (0,0) ns

theorem subtotalTail_eq (c : Params) (p d : ℤ) (n : ℕ) (ns : List Node) :
    subtotalTail c p d n ns = sumAt c p d n ns := by
  simp [subtotalTail, subtotalTailLoop_eq, plus]

end Fujii.SharpnessHardyFast
