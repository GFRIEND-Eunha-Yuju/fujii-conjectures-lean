import Fujii.SharpnessHardySignsExp

/-! Integer evaluation of the signed odd powers and dyadic Euler weights. All operations
in the endpoint test reduce in the kernel. The two precisions correspond to the two
parts of the ordinate catalog. -/

namespace Fujii.SharpnessHardySigns

structure Params where
  m : ℕ
  j : ℕ
  bits : ℕ
  logSquares : ℕ
  logTerms : ℕ
  logSlack : ℕ
  logExpBits : ℕ
  logBits : ℕ
  powerSquares : ℕ
  powerTerms : ℕ
  powerBits : ℕ
  termBits : ℕ

def low : Params := ⟨1402, 272, 160, 10, 26, 37, 134, 117, 20, 25, 116, 100⟩
def high : Params := ⟨4218, 1856, 3712, 64, 62, 100, 3598, 3581, 72, 64, 3585, 3566⟩
def Params.scale (c : Params) : ℤ := 2^c.bits

/-- The logarithm numerator and the dyadic Euler coefficient of a single odd base. -/
structure Node where
  q : ℤ
  weight : ℤ
  deriving Inhabited

def pascal (j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => let prev := pascal j k
           let binom := prev.1 * (j-k) / (k+1)
           (binom, prev.2 + binom)

def weightAt (c : Params) (n : ℕ) : ℤ :=
  if n < c.m then 2^c.j else (2^c.j : ℤ) - ((pascal c.j (n-c.m)).2 : ℤ)

def nodeCheck (c : Params) (n : ℕ) (v : Node) : Bool :=
  let b : ℤ := 1+2*n
  let a := integerExp (-v.q,0) c.scale c.scale c.logSquares c.logTerms
  decide (0 ≤ v.q ∧ v.q ≤ 12*c.scale ∧ b ≤ 16384 ∧
    |b*a.1-c.scale| ≤ 2^c.logSlack ∧ v.weight = weightAt c n)

def allFrom (ok : ℕ → Node → Bool) : ℕ → List Node → Bool
  | _, [] => true
  | n, v::vs => ok n v && allFrom ok (n+1) vs

def scaleGaussian (b : ℤ) (v : Gaussian) : Gaussian := (b*v.1,b*v.2)
def powerAt (c : Params) (p d q : ℤ) : Gaussian :=
  integerExp (-d*q,-2*p*q) (2*d*c.scale) c.scale c.powerSquares c.powerTerms

def signedAt (c : Params) (p d : ℤ) (n : ℕ) (v : Node) : Gaussian :=
  scaleGaussian (if n%2 = 0 then 1 else -1) (powerAt c p d v.q)

def sweep (f : ℕ → Node → Gaussian) : ℕ → List Node → Gaussian
  | _, [] => (0,0)
  | n, v::vs => plus (f n v) (sweep f (n+1) vs)

def numerator (c : Params) (rows : List Node) (p d : ℤ) : Gaussian :=
  sweep (fun n v ↦ scaleGaussian v.weight (signedAt c p d n v)) 0 rows

def totalDen (c : Params) : ℤ := 2^c.j * c.scale

/-- The integer test gives a scaled complex disk of radius `3/2`. -/
def inside (D U : ℤ) (v center : Gaussian) : Bool :=
  decide (2*(|D*v.1-U*center.1| + |D*v.2-U*center.2|) ≤ 3*U)

def endpointCheck (c : Params) (rows : List Node) (p d : ℤ) (center : Gaussian) : Bool :=
  inside (256*d) (totalDen c) (numerator c rows p d) center

end Fujii.SharpnessHardySigns
