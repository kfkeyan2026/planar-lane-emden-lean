import LinearCompactWeakSecondFourier
import LinearCompactH2PoissonSource
import LinearEuclideanPlaneCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped FourierTransform ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {u : E → ℝ} (K : Set E)
  (w : DeGiorgi.MemW1pWitness 2 u univ)
  (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)

theorem supported_function_hasCompactSupport (hK : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) : HasCompactSupport u := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (hu x hn)

include w in
theorem compactH2_source_integrable (hK : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) : Integrable u := by
  apply supported_memLp_two_integrable hK _ hu
  simpa only [Measure.restrict_univ] using w.memLp

/-- The genuine second weak derivatives of a compact H2 function have
their exact native Fourier symbols, for the same Sobolev witnesses. -/
theorem compactH2Second_fourier (hK : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) (i j : Fin 2) (ξ : E) :
    𝓕 (fun x => (compactH2Second K w wd i j x : ℂ)) ξ =
      (-4 * (Real.pi : ℂ)^2 * (ξ i : ℂ) * (ξ j : ℂ)) *
        𝓕 (fun x => (u x : ℂ)) ξ :=
  compact_weak_second_partial_fourier
    (compactH2_source_integrable K w hK hu)
    (compactH2First_integrable K w hK i)
    (compactH2Second_integrable K w wd hK i j)
    (supported_function_hasCompactSupport K hK hu)
    (compactH2First_hasCompactSupport K w hK i)
    (compactH2Second_hasCompactSupport K w wd hK i j) i j ξ
    (compactH2First_weak K w hK hu i)
    (compactH2Second_weak K w wd hK hu i j)

theorem compactH2NegativeLaplacian_hasCompactSupport (hK : IsCompact K) :
    HasCompactSupport (compactH2NegativeLaplacian K w wd) :=
  ((compactH2Second_hasCompactSupport K w wd hK 0 0).add
    (compactH2Second_hasCompactSupport K w wd hK 1 1)).neg

theorem nativeFourier_ofReal_negative_add {f g : E → ℝ}
    (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    𝓕 (fun x => ((-(f x + g x) : ℝ) : ℂ)) ξ =
      -(𝓕 (fun x => (f x : ℂ)) ξ + 𝓕 (fun x => (g x : ℂ)) ξ) := by
  have ha := congrFun
    (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (innerSL ℝ).continuous₂
      (show Integrable (fun x : E => (f x : ℂ)) from hf.ofReal)
      (show Integrable (fun x : E => (g x : ℂ)) from hg.ofReal)) ξ
  simp only [Real.fourier_eq, Complex.ofReal_neg, Complex.ofReal_add,
    smul_neg, integral_neg]
  congr 1

theorem compactH2NegativeLaplacian_fourier (hK : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) (ξ : E) :
    𝓕 (fun x => (compactH2NegativeLaplacian K w wd x : ℂ)) ξ =
      (4 * (Real.pi : ℂ)^2 * ((ξ 0)^2 + (ξ 1)^2 : ℝ)) *
        𝓕 (fun x => (u x : ℂ)) ξ := by
  change 𝓕 (fun x => ((-(compactH2Second K w wd 0 0 x +
    compactH2Second K w wd 1 1 x) : ℝ) : ℂ)) ξ = _
  rw [nativeFourier_ofReal_negative_add
    (compactH2Second_integrable K w wd hK 0 0)
    (compactH2Second_integrable K w wd hK 1 1),
    compactH2Second_fourier K w wd hK hu, compactH2Second_fourier K w wd hK hu]
  push_cast
  ring

end RadialPower.ProjectedLinear
