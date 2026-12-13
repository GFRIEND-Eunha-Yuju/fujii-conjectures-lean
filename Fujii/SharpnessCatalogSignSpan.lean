import Fujii.SharpnessCatalogWindow

/-! Balanced assembly of strict sign proofs at the original catalog endpoints. -/
namespace Fujii.SharpnessFine.PairBounds

/-- A half-open span of strict Hardy signs, indexed by original zero-based catalog indices. -/
def SignSpan (a b : ℕ) : Prop := ∀ i : Fin 1000, a ≤ i.val → i.val < b → CatalogSign i

open Fujii.SharpnessHardySigns
attribute [local irreducible] SharpnessZeroCatalog.betaHardy catalogLo catalogHi

theorem SignSpan.single (j : Fin 1000)
    (h : SharpnessZeroCatalog.betaHardy (catalogLo j) *
      SharpnessZeroCatalog.betaHardy (catalogHi j) < 0) : SignSpan j.val (j.val + 1) := by
  intro i hl hu
  have e : i = j := Fin.ext (by omega)
  subst i
  exact h

theorem SignSpan.join {a m b : ℕ} (l : SignSpan a m) (r : SignSpan m b) : SignSpan a b := by
  intro i hlo hhi
  exact if h : i.val < m then l i hlo h else r i (Nat.le_of_not_gt h) hhi

end Fujii.SharpnessFine.PairBounds
