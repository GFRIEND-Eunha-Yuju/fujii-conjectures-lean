module

public import PrimeNumberTheoremAnd.Fourier

/-! The shared declarations are supplied once by `PrimeNumberTheoremAnd`.
This file preserves the import interface of the port. -/

@[expose] public def instCoeForallRealForallComplex_vendor {E : Type*} :
    Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
