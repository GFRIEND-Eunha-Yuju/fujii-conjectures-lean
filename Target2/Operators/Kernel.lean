/-
The kernel `K_{1,ℓ}` in relative coordinates.

Sources: [LWW] (4.13) (major arcs `𝔐₁`) and p. 36 (the kernel); draft 7.5b.
-/
import Target2.Operators.Setup

open scoped BigOperators
open Real

noncomputable section

namespace Target2

/-- `‖x‖`: distance from `x` to the nearest integer. -/
def distInt (x : ℝ) : ℝ := |x - round x|

namespace Data
variable (D : Data)

/-- `𝔐₁ = ⋃_{1 ≤ k ≤ L^{A₀}, 0 ≤ j < k, (j,k) = 1} {φ ∈ 𝕋 : ‖φ - j/k‖ ≤ 2 L^{A₀} / Y}`,
with `𝕋` represented by `[0, 1)`. [LWW] (4.13). -/
def majorArcs : Set ℝ :=
  {φ | 0 ≤ φ ∧ φ < 1 ∧ ∃ k j : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ D.L ^ D.A₀ ∧ j < k ∧ Nat.Coprime j k ∧
    distInt (φ - j / k) ≤ 2 * D.L ^ D.A₀ / D.Y}

/-- `∫_{𝔐₁} e(θ w) dθ`. -/
def arcIntegral (w : ℝ) : ℂ :=
  ∫ θ in D.majorArcs, Complex.exp (((2 * π * θ * w : ℝ) : ℂ) * Complex.I)

open Classical in
/-- `K_{1,ℓ}(z, z'; D, a, b) = (d₀/D) η(a/Y) η(b/Y) ψ₁(t'/Y) ϱ^{(ω_ℓ(z)+ω_ℓ(z'))/2 - K(J+1)}
  · {1[t' = b - a] - ∫_{𝔐₁} e(θ(t' - b + a)) dθ}`, `t' = det(z, z')/D`. [LWW] p. 36.
The condition `t' = b - a` is written `det(z, z') = D (b - a)`, avoiding division. -/
def kernel (ell : ℕ → ℕ) (z z' : Vec) (Dp a b : ℕ) : ℂ :=
  let t' : ℝ := (det2 z z' : ℝ) / Dp
  (((D.d₀ : ℝ) / Dp * D.η (a / D.Y) * D.η (b / D.Y) * D.ψ₁ (t' / D.Y)
      * D.rho' ^ (((D.omega ell z : ℝ) + D.omega ell z') / 2 - D.K * (D.J + 1)) : ℝ) : ℂ)
    * ((if det2 z z' = (Dp : ℤ) * ((b : ℤ) - a) then 1 else 0) - D.arcIntegral (t' - b + a))

end Data

end Target2

end
