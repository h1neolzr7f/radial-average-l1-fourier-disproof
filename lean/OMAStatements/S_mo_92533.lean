import Mathlib

/-! Source: https://mathoverflow.net/questions/92533 -/

open MeasureTheory

namespace OMA.S_mo_92533

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Rot (n : ℕ) := ↥(Matrix.specialOrthogonalGroup (Fin n) ℝ)
instance (n : ℕ) : MeasurableSpace (Rot n) :=
  MeasurableSpace.comap (fun R : Rot n => (R : Matrix (Fin n) (Fin n) ℝ))
    (inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ)))

noncomputable def radial {n : ℕ} (μ : Measure (Rot n)) (f : V n → ℂ) (x : V n) : ℂ :=
  ∫ R, f ((R : Matrix (Fin n) (Fin n) ℝ).mulVec x) ∂μ

noncomputable def fourier {n : ℕ} (f : V n → ℂ) (ξ : V n) : ℂ :=
  ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (∑ i, (x i : ℂ) * ξ i)) * f x

/-- Is a nowhere-vanishing Fourier transform necessary for approximation of
the radial average in L¹ by finite linear combinations of translates? -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (μ : Measure (Rot n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : V n → ℂ),
    Integrable f →
    (∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (v : Fin m → V n),
      (∫ x, ‖radial μ f x - ∑ j, c j * f (x + v j)‖) < ε) →
    ∀ ξ : V n, fourier f ξ ≠ 0 := by sorry

end OMA.S_mo_92533
