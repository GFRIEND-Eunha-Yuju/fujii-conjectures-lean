/-
The two good-state conditions, [LWW] (4.26) and (4.27), at parameter
`r = τ(w)/τ(z)` with `det(z, w) = 1` ([LWW] p. 36; draft 7.3(vi), 7.5b).
-/
import Target2.Operators.Kernel

open scoped BigOperators
open Real

noncomputable section

namespace Target2

namespace Data
variable (D : Data)

/-- `D̃ = ∏_i ∏_{j ≠ h_i} p_{i,j}`. [LWW] before (4.26). -/
def dropProd (pl : Lists D.K D.J) (h : Fin D.K → Fin (D.J + 1)) : ℕ :=
  ∏ i, ∏ j ∈ Finset.univ.erase (h i), pl i j

/-- Condition (4.26): for every `h` with `D̃ ∈ [d₀, 2d₀)` and every integer
`1 ≤ l ≤ Y^{0.2}`: `‖l D̃ r‖ > Y^{-0.7}`. -/
def Good1 (pl : Lists D.K D.J) (r : ℝ) : Prop :=
  ∀ h : Fin D.K → Fin (D.J + 1), D.d₀ ≤ D.dropProd pl h → D.dropProd pl h < 2 * D.d₀ →
    ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ D.Y ^ (0.2 : ℝ) →
      D.Y ^ (-0.7 : ℝ) < distInt (l * D.dropProd pl h * r)

/-- The event inside the sum of (4.27), for a nonempty `I` with largest element
`istar` and primes `q_i` (`i ∉ I`): there are `h, h'` and primes `q_j, q'_j ∈ P_j`
(`j ∈ I \ {i*}`) with `D̃ Z_I ≠ D̃' Z'_I` and
`‖(D̃ Z_I - D̃' Z'_I) T_f r‖ < 100 exp(-L^{a_{i*}})`, where `T_f = ∏_{i ∉ I} q_i`. -/
def Bad2 (pl : Lists D.K D.J) (r : ℝ) (I : Finset (Fin D.K)) (istar : Fin D.K)
    (q : {i // i ∉ I} → ℕ) : Prop :=
  ∃ h h' : Fin D.K → Fin (D.J + 1), ∃ qI qI' : Fin D.K → ℕ,
    (∀ j ∈ I.erase istar, qI j ∈ D.P j ∧ qI' j ∈ D.P j) ∧
    D.dropProd pl h * ∏ j ∈ I.erase istar, qI j ≠
      D.dropProd pl h' * ∏ j ∈ I.erase istar, qI' j ∧
    distInt ((((D.dropProd pl h * ∏ j ∈ I.erase istar, qI j : ℕ) : ℝ) -
        ((D.dropProd pl h' * ∏ j ∈ I.erase istar, qI' j : ℕ) : ℝ)) * ((∏ i, q i : ℕ) : ℝ) * r)
      < 100 * exp (-(D.L ^ D.a istar))

open Classical in
/-- Condition (4.27): for every nonempty `I ⊆ {1, …, K}` with largest element `i*`,
`∑_{q_i ∈ P_i (i ∉ I)} ∏_{i ∉ I} 1/(q_i V_i) · 1[Bad2] ≤ exp(-L^{a_{i*}}/4)`. -/
def Good2 (pl : Lists D.K D.J) (r : ℝ) : Prop :=
  ∀ (I : Finset (Fin D.K)) (hI : I.Nonempty),
    ∑ q ∈ Fintype.piFinset (fun i : {i // i ∉ I} => D.P i.1),
        (∏ i, (1 : ℝ) / (q i * D.V i.1)) * (if D.Bad2 pl r I (I.max' hI) q then 1 else 0)
      ≤ exp (-(D.L ^ D.a (I.max' hI)) / 4)

/-- A state `(z, 𝐩)` is good if (4.26) and (4.27) hold with `r = τ(w)/τ(z)` for the
complements `w` of `z`. (Both conditions depend only on `r` modulo 1, and
complements differ by multiples of `z`, which change `r` by integers.) -/
def Good (pt : Point D) (z : Vec) (pl : Lists D.K D.J) : Prop :=
  ∀ w : Vec, det2 z w = 1 →
    D.Good1 pl (tau pt.ρ w / tau pt.ρ z) ∧ D.Good2 pl (tau pt.ρ w / tau pt.ρ z)

end Data

end Target2

end
