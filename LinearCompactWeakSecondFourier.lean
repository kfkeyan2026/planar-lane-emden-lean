import LinearCompactWeakFourier
import ProjectionCompactSobolevExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set
open scoped FourierTransform ContDiff RealInnerProductSpace InnerProductSpace
namespace RadialPower.ProjectedLinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Two genuine weak differentiations give the second Fourier symbol.
No differentiability of the representatives is required. -/
theorem compact_weak_second_fourier {f g h : V → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hhc : HasCompactSupport h) (m n ξ : V)
    (hw₁ : ∀ φ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, f x * fderiv ℝ φ x m) = -(∫ x, g x * φ x))
    (hw₂ : ∀ φ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, g x * fderiv ℝ φ x n) = -(∫ x, h x * φ x)) :
    𝓕 (fun x => (h x : ℂ)) ξ =
      (-4 * (Real.pi : ℂ)^2 * (inner ℝ m ξ : ℂ) * (inner ℝ n ξ : ℂ)) *
        𝓕 (fun x => (f x : ℂ)) ξ := by
  rw [compact_weak_directional_fourier hg hh hgc hhc n ξ hw₂,
    compact_weak_directional_fourier hf hg hfc hgc m ξ hw₁]
  calc
    _ = 4 * (Real.pi : ℂ)^2 * (Complex.I * Complex.I) *
        (inner ℝ m ξ : ℂ) * (inner ℝ n ξ : ℂ) *
          𝓕 (fun x => (f x : ℂ)) ξ := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The native Sobolev weak partial derivative, on the whole physical
plane, satisfies the actual Fourier formula. -/
theorem compact_weak_partial_fourier {f g : E → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (i : Fin 2) (ξ : E)
    (hw : DeGiorgi.HasWeakPartialDeriv i g f univ) :
    𝓕 (fun x => (g x : ℂ)) ξ =
      (2 * Real.pi * Complex.I * (ξ i : ℂ)) * 𝓕 (fun x => (f x : ℂ)) ξ := by
  have h := compact_weak_directional_fourier hf hg hfc hgc
    (EuclideanSpace.single i 1) ξ (fun φ hφ hc => by
      simpa only [setIntegral_univ] using hw φ hφ hc (subset_univ _))
  simpa only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] using h

/-- The second weak partial derivatives are identified using the actual
Sobolev integration-by-parts relation twice. -/
theorem compact_weak_second_partial_fourier {f g h : E → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hhc : HasCompactSupport h) (i j : Fin 2) (ξ : E)
    (hw₁ : DeGiorgi.HasWeakPartialDeriv i g f univ)
    (hw₂ : DeGiorgi.HasWeakPartialDeriv j h g univ) :
    𝓕 (fun x => (h x : ℂ)) ξ =
      (-4 * (Real.pi : ℂ)^2 * (ξ i : ℂ) * (ξ j : ℂ)) *
        𝓕 (fun x => (f x : ℂ)) ξ := by
  have h := compact_weak_second_fourier hf hg hh hfc hgc hhc
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ξ
    (fun φ hφ hc => by simpa only [setIntegral_univ] using hw₁ φ hφ hc (subset_univ _))
    (fun φ hφ hc => by simpa only [setIntegral_univ] using hw₂ φ hφ hc (subset_univ _))
  simpa only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] using h

end RadialPower.ProjectedLinear
