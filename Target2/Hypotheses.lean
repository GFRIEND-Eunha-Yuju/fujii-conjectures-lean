/-
The external inputs of Theorem D, as explicit propositions. Nothing here is an
`axiom`: each is a `Prop` that appears as a hypothesis of the theorems in
`Statement.lean`.
-/
import Target2.Operators.Moment

open scoped BigOperators
open Real Filter Topology

namespace Target2

/-- GRH for Dirichlet L-functions: every zero in the open critical strip has
real part `1/2`. -/
def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

open Classical in
/-- The bilinear (Type II) sum at shift `N` over a dyadic box:
`∑_{M < m ≤ 2M} ∑_{N₂ < n ≤ 2N₂} ∑_{a ∈ 𝒜, a ∣ N - mn} α_m β_n c((N - mn)/a)`,
with `α_m = μ(m) · 1[m rough, (m, N) = 1] · m^{-s}`. -/
noncomputable def typeIISum (N : ℕ) {K : ℕ} (a : Fin K → ℝ) (M N₂ : ℕ) (s : ℂ)
    (β c : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N₂ (2 * N₂),
    ∑ b ∈ (Finset.range (N + 1)).filter (· ∈ markedProducts N a),
      if m * n < N ∧ b ∣ N - m * n ∧ IsRough (roughLevel N) m ∧ Nat.Coprime m N then
        (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s) * β n * c ((N - m * n) / b)
      else 0

/-- **The Type II estimate at shift `N`** (conclusion of sections 5–7 of the draft).
For every `A` there is `K₀` such that for `K ≥ K₀` marked prime ranges the
bilinear sum is `O(M N₂ (log N)^{-A})`, for every bounded cofactor function `c`
and every second coefficient `β` bounded by `log N` and supported on rough
integers coprime to `N`.

The box is tied to a scale `x` exactly as in sections 2.1 and 5 of the draft:
`N (log N)^{-A-2} ≤ x ≤ N/2`, `M, N₂ ≥ x^{1/5}/2` and `M N₂ ≍ x`. Without the
lower bound on `M N₂` the statement would almost certainly be false (heuristic, not proved): when `M N₂` is a small
power of `N` the cofactors `(N - mn)/b` are essentially distinct, and `c` can be
chosen to cancel the sign of `μ(m)`. -/
def TypeIIShiftN : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ a : Fin K → ℝ,
    StrictMono a → (∀ i, 1 / 10 < a i ∧ a i < 1 / 5) →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ x : ℝ, (N : ℝ) / (log N) ^ (A + 2) ≤ x → 2 * x ≤ N →
      ∀ M N₂ : ℕ, x ^ (1 / 5 : ℝ) / 2 ≤ M → x ^ (1 / 5 : ℝ) / 2 ≤ N₂ →
        x / 4 ≤ (M * N₂ : ℝ) → (M * N₂ : ℝ) ≤ 2 * x →
      ∀ v : ℝ, |v| ≤ x ^ 3 →
      ∀ β c : ℕ → ℂ,
        (∀ n, ‖β n‖ ≤ log N) →
        (∀ n, β n ≠ 0 → IsRough (roughLevel N) n ∧ Nat.Coprime n N) →
        (∀ q, ‖c q‖ ≤ 1) →
        ‖typeIISum N a M N₂ ((1 / log N : ℝ) + v * Complex.I) β c‖
          ≤ C * (M * N₂ : ℝ) / (log N) ^ A

/-- **The operator bound (H)** of the draft, section 7.5b:
`|ℳ_R(u, v, ρ; κ)| ≪ (log N)^{-2R(E₀+4)}`, uniformly in `u, v, ρ, κ`, taken from
Lü–Wang–Wu sections 4.6–4.7 (compatibility with shift `N` and with `κ`: draft 7.6).

Quantifiers. `K₀` and the major-arc parameter `A₀` depend on `E₀` and `B` only.
The constant `C` and the threshold `N₀` may depend on everything fixed before
them, including the cutoffs `η`, `ψ₁` and the damping `ϱ`. The scales are those
of the draft, sections 2.1, 5 and 7.4: `N (log N)^{-B} ≤ x ≤ N/2`,
`M, N₂ ≥ x^{1/5}/2`, `M N₂ ≍ x`, `U = d₀ Y M`, `W = N₂`, `d₀` a power of two.
No size condition is put on `Y` or `d₀`: outside the natural ranges the kernel
vanishes identically and the moment is zero.

The draft states (H) only as 'uniformly in u, v, ρ, κ'; the ranges of the
scales are made explicit here for the first time and are not checked line by
line against [LWW] 4.6–4.7. When `M N₂` is smaller than `N` the condition
`g̃ z ∈ Ω` confines `z₂` to a strip narrower than the kernel's window `|t'| ≤ 8Y`
(in [LWW], at shift 2, it never does). By the draft 7.6(d) the position enters
the operator bounds only as a diagonal multiplier of modulus at most 1, so this
should not matter; that argument is the one thing (H) adds to [LWW]. -/
def OperatorBoundH : Prop :=
  ∀ E₀ B : ℝ, 0 < E₀ → 0 < B → ∃ K₀ : ℕ, ∃ A₀ : ℝ, ∀ K : ℕ, K₀ ≤ K → ∀ a : Fin K → ℝ,
    StrictMono a → (∀ i, 1 / 10 < a i ∧ a i < 1 / 5) →
    ∀ rho' : ℝ, 0 < rho' → rho' < 1 →
    ∀ η ψ₁ : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
      (∀ t, 0 ≤ η t ∧ η t ≤ 1) → (∀ t, η t ≠ 0 → 1 ≤ t ∧ t ≤ 4) →
      (∀ t, 0 ≤ ψ₁ t ∧ ψ₁ t ≤ 1) → (∀ t, |t| ≤ 4 → ψ₁ t = 1) → (∀ t, 8 ≤ |t| → ψ₁ t = 0) →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ x : ℝ, (N : ℝ) / (log N) ^ B ≤ x → 2 * x ≤ N →
      ∀ M N₂ : ℕ, x ^ (1 / 5 : ℝ) / 2 ≤ M → x ^ (1 / 5 : ℝ) / 2 ≤ N₂ →
        x / 4 ≤ (M * N₂ : ℝ) → (M * N₂ : ℝ) ≤ 2 * x →
      ∀ Y : ℝ, 0 < Y → ∀ l : ℕ,
      ∀ D : Data, D = ⟨N, K, a, Y, 2 ^ l, 2 ^ l * Y * M, N₂, A₀, rho', η, ψ₁⟩ →
      ∀ pt : Point D, D.U ≤ pt.u → pt.u ≤ 16 * D.U → D.W ≤ pt.v → pt.v ≤ 2 * D.W →
        0 ≤ pt.ρ → pt.ρ < 1 →
        ‖D.moment pt‖ ≤ C * (log N) ^ (-(2 * (momentOrder N : ℝ) * (E₀ + 4)))

end Target2
