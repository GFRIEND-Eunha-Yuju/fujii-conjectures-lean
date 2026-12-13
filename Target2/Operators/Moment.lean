/-
The operators `𝒮`, `𝒢`, `𝒯`, `𝒯*`, `𝒜 = 𝒢𝒮𝒯𝒮𝒢` and the moment `ℳ_R(u, v, ρ; κ)`.

Sources: [LWW] (4.23), the formula for `T₁*` after (4.24), (4.32), (4.34),
(4.91), (4.93); draft 7.5b.

Operators are plain maps on functions `Vec → Lists → ℂ`. Only values at states
are ever read: `𝒯` and the inner product sum over states, and `𝒮`, `𝒢` act
pointwise in `z`. Sums over `z ∈ ℤ²` are `finsum`s; the set of `z` with
`g̃ z ∈ Ω` is finite when `u > 0` and `N > 0`.
-/
import Target2.Operators.GoodStates

open scoped BigOperators
open Real

noncomputable section

namespace Target2

namespace Data
variable (D : Data)

/-- Functions on (candidate) states. -/
abbrev Fn := Vec → Lists D.K D.J → ℂ

/-- `𝒮`: average over permutations within each list. [LWW] (4.32). -/
def opS (f : D.Fn) : D.Fn := fun z pl =>
  (1 / ((D.J + 1).factorial : ℂ) ^ D.K) *
    ∑ σ : Fin D.K → Equiv.Perm (Fin (D.J + 1)), f z (fun i j => pl i (σ i j))

open Classical in
/-- `𝒢`: restriction to good states. [LWW] (4.34) and p. 36. -/
def opG (pt : Point D) (f : D.Fn) : D.Fn := fun z pl =>
  if D.Good pt z pl then f z pl else 0

open Classical in
/-- `𝒯_{ℓ,κ}`. [LWW] p. 35–36 (their `T_{1,ℓ}`), with `a = ∏ p'_i`, `b = ∏ p_{i,J+1}`. -/
def opT (pt : Point D) (ell : ℕ → ℕ) (f : D.Fn) : D.Fn := fun z pl =>
  if D.d₀ ≤ D.sharedProd pl ∧ D.sharedProd pl < 2 * D.d₀ then
    ((∏ i, 1 / D.V i : ℝ) : ℂ) * ∑ p' ∈ D.newPrimes pl, ∑ᶠ z' : Vec,
      if D.IsState pt ell z' (D.replaceLast pl p') then
        D.kernel ell z z' (D.sharedProd pl) (∏ i, p' i) (D.lastProd pl)
          * f z' (D.replaceLast pl p')
      else 0
  else 0

open Classical in
/-- `𝒯*_{ℓ,κ}`: [LWW]'s formula for `T₁*` (kernel `K(z', z; D, b, a)`), with a
complex conjugate so that it is the adjoint whether or not the kernel is real.
(The kernel is real, since `𝔐₁` is symmetric; that is not proved here.) -/
def opTstar (pt : Point D) (ell : ℕ → ℕ) (f : D.Fn) : D.Fn := fun z pl =>
  if D.d₀ ≤ D.sharedProd pl ∧ D.sharedProd pl < 2 * D.d₀ then
    ((∏ i, 1 / D.V i : ℝ) : ℂ) * ∑ p' ∈ D.newPrimes pl, ∑ᶠ z' : Vec,
      if D.IsState pt ell z' (D.replaceLast pl p') then
        (starRingEnd ℂ) (D.kernel ell z' z (D.sharedProd pl) (D.lastProd pl) (∏ i, p' i))
          * f z' (D.replaceLast pl p')
      else 0
  else 0

/-- `𝒜_{ℓ,κ} = 𝒢 𝒮 𝒯 𝒮 𝒢`. [LWW] (4.91). -/
def opA (pt : Point D) (ell : ℕ → ℕ) (f : D.Fn) : D.Fn :=
  D.opG pt (D.opS (D.opT pt ell (D.opS (D.opG pt f))))

/-- `𝒜*_{ℓ,κ} = 𝒢 𝒮 𝒯* 𝒮 𝒢` (using `𝒢* = 𝒢`, `𝒮* = 𝒮`). -/
def opAstar (pt : Point D) (ell : ℕ → ℕ) (f : D.Fn) : D.Fn :=
  D.opG pt (D.opS (D.opTstar pt ell (D.opS (D.opG pt f))))

open Classical in
/-- `⟨f₁, f₂⟩_{ℓ,κ} = ∏_i V_i^{-(J+1)} ∑_{(z,𝐩) ∈ 𝒮_{ℓ,κ}} conj(f₁) f₂`. [LWW] after (4.93). -/
def inner (pt : Point D) (ell : ℕ → ℕ) (f₁ f₂ : D.Fn) : ℂ :=
  ((∏ i, (D.V i ^ (D.J + 1))⁻¹ : ℝ) : ℂ) * ∑ pl ∈ D.allLists, ∑ᶠ z : Vec,
    if D.IsState pt ell z pl then (starRingEnd ℂ) (f₁ z pl) * f₂ z pl else 0

open Classical in
/-- `u_{z₀}(z, 𝐩) = 1[z = z₀]`, `z₀ = (1, 0)`. -/
def baseFn : D.Fn := fun z _ => if z = (1, 0) then 1 else 0

/-- All choices of one encoded line `ℓ_p ∈ {0, …, p}` for each `p ∈ 𝒫`. -/
def lineChoices : Finset ((p : ℕ) → p ∈ D.allP → ℕ) :=
  D.allP.pi (fun p => Finset.range (p + 1))

open Classical in
/-- Extend a choice of lines on `𝒫` to a function on `ℕ` (value irrelevant off `𝒫`). -/
def toLines (c : (p : ℕ) → p ∈ D.allP → ℕ) : ℕ → ℕ :=
  fun p => if h : p ∈ D.allP then c p h else 0

/-- `ℳ_R(u, v, ρ; κ) = ∏_{p ∈ 𝒫} 1/(p+1) · ∑_ℓ ⟨u_{z₀}, (𝒜_{ℓ,κ} 𝒜*_{ℓ,κ})^R u_{z₀}⟩_{ℓ,κ}`.
[LWW] (4.93); draft 7.5b. -/
def moment (pt : Point D) : ℂ :=
  ((∏ p ∈ D.allP, 1 / ((p : ℝ) + 1) : ℝ) : ℂ) * ∑ c ∈ D.lineChoices,
    D.inner pt (D.toLines c) D.baseFn
      ((fun f => D.opA pt (D.toLines c) (D.opAstar pt (D.toLines c) f))^[momentOrder D.N]
        D.baseFn)

end Data

end Target2

end
