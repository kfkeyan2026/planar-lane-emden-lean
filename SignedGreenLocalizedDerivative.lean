import SignedGreenChartIntegral
import SignedGreenOriginalKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem canonicalGreen_hasFDerivWithinAt {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {x ξ : Plane} (hx : x ∈ closure Ω) (hξ : ξ ∈ Ω) (hne : x ≠ ξ) :
    HasFDerivWithinAt (fun y => canonicalGreen hΩ hΩb hgraph (y,ξ))
      (canonicalSpatialDerivative hΩ hΩb hgraph (x,ξ)) (closure Ω) x := by
  have hlog : DifferentiableAt ℝ (fun y => logarithmicFundamental (y-ξ)) x :=
    differentiableAt_comp_sub ξ |>.mpr
      ((logarithmicFundamental_contDiffAt (sub_ne_zero.mpr hne)).differentiableAt (by norm_num))
  have hR : DifferentiableWithinAt ℝ (fun y => regularPartJoint hΩ hΩb hgraph (y,ξ))
      (closure Ω) x := by
    have he : (fun y => regularPartJoint hΩ hΩb hgraph (y,ξ)) =
        greenRegularPart hΩ hΩb hgraph ξ hξ :=
      funext (regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ)
    rw [he]
    exact (greenRegularPart_spec hΩ hΩb hgraph ξ hξ).1.differentiableOn (by norm_num) x hx
  exact (hlog.differentiableWithinAt.sub hR).hasFDerivWithinAt

theorem localized_canonicalGreen_hasFDerivWithinAt {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hK : K ⊆ closure Ω) (χ : Plane → ℝ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ))
    {x : Plane} (hx : x ∈ K) (ξ : Plane) :
    HasFDerivWithinAt (fun y => χ ξ * canonicalGreen hΩ hΩb hgraph (y,ξ))
      (χ ξ • canonicalSpatialDerivative hΩ hΩb hgraph (x,ξ)) K x := by
  by_cases hz : χ ξ = 0
  · simpa only [hz,zero_mul,zero_smul] using (hasFDerivWithinAt_const (0 : ℝ) x K)
  · have hξ : ξ ∈ tsupport χ := subset_tsupport χ hz
    have hne : x ≠ ξ := fun he => (disjoint_left.mp hsep hx) (he ▸ hξ)
    have hh := (canonicalGreen_hasFDerivWithinAt hΩ hΩb hgraph (hK hx) (hχΩ hξ) hne).mono hK
    convert hh.const_smul (χ ξ) using 1 <;> rfl

/-- On a genuine compact convex chart image separated from the source
cutoff, the original-domain Green integral has its actual integrated
spatial derivative, including boundary points of the image. -/
theorem original_localized_green_chart_derivative {Ω S : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hSc : IsCompact S) (hS : Convex ℝ S)
    (T : Plane ≃ₜ Plane) (hT : ContDiff ℝ 1 T) (hTi : Differentiable ℝ T.symm)
    (hTS : T '' S ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint (T '' S) (tsupport χ))
    {f : Plane → ℝ} (hf : IntegrableOn f Ω)
    {x : Plane} (hx : x ∈ T '' S) :
    HasFDerivWithinAt (fun z => ∫ y in Ω, (χ y * canonicalGreen hΩ hΩb hgraph (z,y))*f y)
      (∫ y in Ω, f y • (χ y • canonicalSpatialDerivative hΩ hΩb hgraph (x,y))) (T '' S) x := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  have hh := chart_kernel_hasFDerivWithinAt hSc hS T hT hTi
    (closedDomainMeasure Ω) ((closedDomain_integrable_iff Ω f).mpr hf)
    (fun z (y : closure Ω) => χ y * canonicalGreen hΩ hΩb hgraph (z,y))
    (fun z (y : closure Ω) => χ y • canonicalSpatialDerivative hΩ hΩb hgraph (z,y))
    (localized_canonicalGreen_continuous hΩ hΩb hgraph hTS χ hχ hχΩ hsep)
    (localized_canonicalDerivative_continuous hΩ hΩb hgraph hTS χ hχ hχΩ hsep)
    (fun z hz y => localized_canonicalGreen_hasFDerivWithinAt hΩ hΩb hgraph hTS χ hχΩ hsep hz y) hx
  have he : (fun z => ∫ y : closure Ω, (χ y * canonicalGreen hΩ hΩb hgraph (z,y))*f y ∂closedDomainMeasure Ω) =
      (fun z => ∫ y in Ω, (χ y * canonicalGreen hΩ hΩb hgraph (z,y))*f y) :=
    funext fun z => closedDomain_integral Ω (fun y => (χ y * canonicalGreen hΩ hΩb hgraph (z,y))*f y)
  have heD := closedDomain_operator_integral Ω
    (fun y => f y • (χ y • canonicalSpatialDerivative hΩ hΩb hgraph (x,y)))
  rw [he,heD] at hh
  exact hh

end RadialPower.SignedGreen
