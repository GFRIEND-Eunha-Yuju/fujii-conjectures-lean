import PrimeRouteReview.ShortJoin
import PrimeRouteReview.FiniteZeroAdapter
import RSBounds.PsiFinite.Final
import RSBounds.Schoenfeld1976PsiThetaLog
import Zeta.Zeros.RiemannHypothesisUpTo.Basic

/-! # The ordinary-prime input for the critical Fujii endpoint

The intervals of the finite `ψ` estimate and the logarithmic `θ` estimate
both contain `2^33`. The latter uses only a bounded-height verification of
RH for the ordinary zeta function, not global ordinary RH.
-/

namespace Fujii.PrimeRouteReview

/-- A finite RH check to height `1895609` supplies the closed height required by the
logarithmic theta estimate. Together with the finite psi estimate this implies the
prime-count lower bound used at the critical sharpness. -/
theorem count_of_finiteRH (h : RiemannHypothesisUpTo 1895609) {x : ℝ} (hx : 599 ≤ x) :
    x / Real.log x + (4/5) * x / (Real.log x)^2 ≤ EffectiveSquares.primeCount x := by
  have hS : TernaryGoldbach.RSBounds.Goals.FiniteRH 1894438.5122 :=
    finite_zero_adapter (by norm_num : (1894438.5122 : ℝ) < 1895609) h
  apply count_of_explicit_psi_and_theta _ _ hx
  · intro t ht1 ht2
    exact PsiFinite.psi_abs_sub_le_four_fifths_sqrt ht1 ht2
  · intro t ht
    exact (TernaryGoldbach.RSBounds.Schoenfeld1976PsiThetaLog.psiThetaLog hS ht).2.le

end Fujii.PrimeRouteReview
