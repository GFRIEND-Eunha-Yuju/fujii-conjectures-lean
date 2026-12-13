/-
Basic objects for the operator bound (H): marked primes as finite sets, prime
lists, lines, the relative coordinate `τ`, and the state set `𝒮_{ℓ,κ}`.

Sources: `target2-grh-draft.md` sections 1, 7.3, 7.5b ("the draft") and
Lü–Wang–Wu, arXiv 2610.20242 ("[LWW]"), (2.12), (4.15)–(4.22), (4.90).
-/
import Target2.Defs

open scoped BigOperators
open Real

noncomputable section

namespace Target2

/-- `P_i` as a finite set. Draft section 1; [LWW] (2.12) with `p ∤ N` added. -/
def markedFinset (N : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊exp ((log N) ^ a)⌋₊ ⌊exp (2 * (log N) ^ a)⌋₊).filter
    (fun p => p.Prime ∧ ¬ p ∣ N)

/-- The finite set agrees with the set `markedPrimes` of `Defs.lean`. -/
theorem mem_markedFinset (N : ℕ) (a : ℝ) (p : ℕ) :
    p ∈ markedFinset N a ↔ p ∈ markedPrimes N a := by
  simp only [markedFinset, markedPrimes, Finset.mem_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
  rw [Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le]
  tauto

/-- `V_i = ∑_{p ∈ P_i} 1/p`. -/
def markedWeight (N : ℕ) (a : ℝ) : ℝ :=
  ∑ p ∈ markedFinset N a, (1 : ℝ) / p

/-- `J = ⌊L^{0.01}⌋`. [LWW] before (4.17). -/
def listLen (N : ℕ) : ℕ := ⌊(log N) ^ (0.01 : ℝ)⌋₊

/-- `R = ⌈L^{1/2}/2⌉`. Draft 7.2. -/
def momentOrder (N : ℕ) : ℕ := ⌈(log N) ^ (1 / 2 : ℝ) / 2⌉₊

/-- Integer vectors `z = (z₁, z₂)`. -/
abbrev Vec := ℤ × ℤ

/-- `det(z, z') = z₁ z₂' - z₂ z₁'`. [LWW] section 4.2. -/
def det2 (z z' : Vec) : ℤ := z.1 * z'.2 - z.2 * z'.1

/-- Prime lists `𝐩 = (𝐩_1, …, 𝐩_K)`, each `𝐩_i` of length `J + 1`. -/
abbrev Lists (K J : ℕ) := Fin K → Fin (J + 1) → ℕ

/-- Encoding of a line in `ℙ¹(𝔽_p)` by `lam ≤ p`: for `lam < p` the line through
`(1, lam)`, for `lam = p` the line through `(0, 1)`. `onLine p lam z` says
`[z]_p` is that line (for `z` primitive). This encoding is ours, replacing
[LWW] (4.15)–(4.16). -/
def onLine (p lam : ℕ) (z : Vec) : Prop :=
  if lam < p then (p : ℤ) ∣ z.2 - lam * z.1 else (p : ℤ) ∣ z.1

/-- `τ(z) = z₁ + ρ z₂`. Draft 7.3(iii), 7.5b. -/
def tau (ρ : ℝ) (z : Vec) : ℝ := z.1 + ρ * z.2

/-- First coordinate of `g̃ z`: `u τ(z)`. Draft 7.5b. -/
def gFst (u ρ : ℝ) (z : Vec) : ℝ := u * tau ρ z

/-- Second coordinate of `g̃ z`: `v τ(z) + N z₂ / u`. Draft 7.5b. -/
def gSnd (N : ℕ) (u v ρ : ℝ) (z : Vec) : ℝ := v * tau ρ z + N * z.2 / u

/-- `g̃ z = z₁ · (u, v) + z₂ · (uρ, (N + uvρ)/u)`: the columns of `g̃` in the draft. -/
theorem gSnd_eq (N : ℕ) (u v ρ : ℝ) (hu : u ≠ 0) (z : Vec) :
    gSnd N u v ρ z = z.1 * v + z.2 * ((N + u * v * ρ) / u) := by
  simp only [gSnd, tau]; field_simp; ring

/-- `det g̃ = N`. -/
theorem det_gtilde (N : ℕ) (u v ρ : ℝ) (hu : u ≠ 0) :
    u * ((N + u * v * ρ) / u) - v * (u * ρ) = N := by
  field_simp; ring

theorem tau_base (ρ : ℝ) : tau ρ (1, 0) = 1 := by simp [tau]

/-- Fixed data of the problem at one `N`. -/
structure Data where
  N : ℕ
  K : ℕ
  a : Fin K → ℝ
  /-- scale of the marked products, [LWW] (4.7) -/
  Y : ℝ
  /-- the dyadic value `d₀`, [LWW] (4.17) -/
  d₀ : ℕ
  /-- `Ω = [U, 16U] × [W, 2W]`; `U = d₀ Y M`, `W = N₂`. [LWW] (4.18) -/
  U : ℝ
  W : ℝ
  /-- major-arc parameter, [LWW] (4.13) -/
  A₀ : ℝ
  /-- damping parameter (`ρ` in [LWW] section 2.3, `ϱ` in the draft 7.5b) -/
  rho' : ℝ
  η : ℝ → ℝ
  ψ₁ : ℝ → ℝ

/-- The point at which the moment is evaluated. -/
structure Point (D : Data) where
  u : ℝ
  v : ℝ
  ρ : ℝ
  /-- `κ_p` for `p ∣ N`, as integers -/
  κ : ℕ → ℤ

namespace Data
variable (D : Data)

def L : ℝ := log D.N
def J : ℕ := listLen D.N
def P (i : Fin D.K) : Finset ℕ := markedFinset D.N (D.a i)
def V (i : Fin D.K) : ℝ := markedWeight D.N (D.a i)

/-- `𝒫 = ⋃_i P_i`. -/
def allP : Finset ℕ := Finset.univ.biUnion D.P

open Classical in
/-- `ω_ℓ(z) = ∑_i ∑_{p ∈ P_i} 1[[z]_p = ℓ_p]`. [LWW] p. 36. -/
def omega (ell : ℕ → ℕ) (z : Vec) : ℕ :=
  ∑ i, ((D.P i).filter (fun p => onLine p (ell p) z)).card

/-- The state set `𝒮_{ℓ,κ}` of the draft 7.5b ([LWW] (4.90), with the parity
condition replaced by the conditions at the primes of `N`). -/
def IsState (pt : Point D) (ell : ℕ → ℕ) (z : Vec) (pl : Lists D.K D.J) : Prop :=
  IsCoprime z.1 z.2 ∧
  (∀ p ∈ D.N.primeFactors, ¬ (p : ℤ) ∣ z.1 + pt.κ p * z.2) ∧
  (D.U ≤ gFst pt.u pt.ρ z ∧ gFst pt.u pt.ρ z ≤ 16 * D.U) ∧
  (D.W ≤ gSnd D.N pt.u pt.v pt.ρ z ∧ gSnd D.N pt.u pt.v pt.ρ z ≤ 2 * D.W) ∧
  (∀ i j, pl i j ∈ D.P i ∧ onLine (pl i j) (ell (pl i j)) z) ∧
  (∀ i, Function.Injective (pl i))

/-- All candidate lists (entries in the right `P_i`), a finite set to sum over. -/
def allLists : Finset (Lists D.K D.J) :=
  Fintype.piFinset (fun i => Fintype.piFinset (fun _ : Fin (D.J + 1) => D.P i))

/-- `D = ∏_i ∏_{j ≤ J} p_{i,j}` (the shared entries). [LWW] (4.22). -/
def sharedProd (pl : Lists D.K D.J) : ℕ := ∏ i, ∏ j : Fin D.J, pl i j.castSucc

/-- `b = ∏_i p_{i,J+1}` (the unshared entries). [LWW] (4.22). -/
def lastProd (pl : Lists D.K D.J) : ℕ := ∏ i, pl i (Fin.last D.J)

/-- `𝐩'`: replace each last entry `p_{i,J+1}` by `p'_i`. [LWW] before (4.22). -/
def replaceLast (pl : Lists D.K D.J) (p' : Fin D.K → ℕ) : Lists D.K D.J :=
  fun i j => if j = Fin.last D.J then p' i else pl i j

open Classical in
/-- Choices of `(p'_i)` with `p'_i ∈ P_i \ {p_{i,1}, …, p_{i,J+1}}`. [LWW] (4.23). -/
def newPrimes (pl : Lists D.K D.J) : Finset (Fin D.K → ℕ) :=
  Fintype.piFinset (fun i => (D.P i).filter (fun p => ∀ j, pl i j ≠ p))

end Data

end Target2

end
