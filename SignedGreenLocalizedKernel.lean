import SignedGreenClosedKernel
import SignedGreenCutoffContinuity
import SignedGreenCompactKernelFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The genuine cutoff Green kernels, including the spatial boundary, form
a jointly continuous family on the original closed domain. -/
theorem localized_canonicalGreen_continuous {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hK : K ⊆ closure Ω) (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ)) :
    Continuous (fun z : K × closure Ω =>
      χ z.2 * canonicalGreen hΩ hΩb hgraph (z.1,z.2)) :=
  continuous_cutoff_kernel hΩ hK χ hχ hχΩ hsep _
    (canonicalGreen_continuous_closed_off_diagonal hΩ hΩb hgraph)

/-- This is the actual spatial derivative within the domain closure,
multiplied by the same source cutoff. -/
theorem localized_canonicalDerivative_continuous {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hK : K ⊆ closure Ω) (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ)) :
    Continuous (fun z : K × closure Ω =>
      χ z.2 • canonicalSpatialDerivative hΩ hΩb hgraph (z.1,z.2)) :=
  continuous_cutoff_kernel hΩ hK χ hχ hχΩ hsep _
    (canonicalSpatialDerivative_continuous_closed_off_diagonal hΩ hΩb hgraph)

/-- Actual weak source convergence gives uniform convergence of the
localized canonical Green integrals on every compact separated target. -/
theorem localized_canonicalGreen_integrals_uniform {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ))
    (μ : Measure (closure Ω)) (f : ℕ → closure Ω → ℝ)
    (hf : ∀ n, Integrable (f n) μ)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n, (∫ y, |f n y| ∂μ) ≤ C)
    (hweak : ∀ ψ : C(closure Ω,ℝ),
      Tendsto (fun n => ∫ y, ψ y * f n y ∂μ) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : K,
      |∫ y, (χ y * canonicalGreen hΩ hΩb hgraph (x,y)) * f n y ∂μ| < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  exact (signed_kernel_integrals_uniform μ f hf hC hmass hweak _
    (localized_canonicalGreen_continuous hΩ hΩb hgraph hK χ hχ hχΩ hsep)).2

/-- Every genuine spatial derivative direction has the same uniform
signed-kernel limit. Differentiation of the integral remains separate. -/
theorem localized_canonicalDerivative_integrals_uniform {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ))
    (μ : Measure (closure Ω)) (f : ℕ → closure Ω → ℝ)
    (hf : ∀ n, Integrable (f n) μ)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n, (∫ y, |f n y| ∂μ) ≤ C)
    (hweak : ∀ ψ : C(closure Ω,ℝ),
      Tendsto (fun n => ∫ y, ψ y * f n y ∂μ) atTop (𝓝 0))
    (v : Plane) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : K,
      |∫ y, (χ y * canonicalSpatialDerivative hΩ hΩb hgraph (x,y) v) * f n y ∂μ| < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  have hc := (localized_canonicalDerivative_continuous hΩ hΩb hgraph hK χ hχ hχΩ hsep).clm_apply
    (continuous_const (y := v))
  exact (signed_kernel_integrals_uniform μ f hf hC hmass hweak _ hc).2

end RadialPower.SignedGreen
