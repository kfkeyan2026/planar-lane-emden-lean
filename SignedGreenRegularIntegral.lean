import SignedGreenClosedOpenKernel
import SignedGreenExteriorDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem localized_regularPart_continuous {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hK : K ⊆ closure Ω) (χ : Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ Ω) :
    Continuous (fun z : K × closure Ω => χ z.2 * regularPartJoint hΩ hΩb hgraph (z.1,z.2)) :=
  continuous_interior_cutoff_kernel hΩ hK χ hχ hs _
    (regularPartJoint_continuous_closed_open hΩ hΩb hgraph)

theorem localized_regularDerivative_continuous {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hK : K ⊆ closure Ω) (χ : Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ Ω) :
    Continuous (fun z : K × closure Ω => χ z.2 • regularPartSpatialDerivative hΩ hΩb hgraph (z.1,z.2)) :=
  continuous_interior_cutoff_kernel hΩ hK χ hχ hs _
    (regularPartSpatialDerivative_continuous_closed_open hΩ hΩb hgraph)

theorem localized_regularPart_hasFDerivWithinAt {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (χ : Plane → ℝ) (hs : tsupport χ ⊆ Ω)
    {x : Plane} (hx : x ∈ closure Ω) (ξ : Plane) :
    HasFDerivWithinAt (fun z => χ ξ * regularPartJoint hΩ hΩb hgraph (z,ξ))
      (χ ξ • regularPartSpatialDerivative hΩ hΩb hgraph (x,ξ)) (closure Ω) x := by
  by_cases hz : χ ξ = 0
  · simpa only [hz,zero_mul,zero_smul] using (hasFDerivWithinAt_const (0 : ℝ) x (closure Ω))
  · have hξ := hs (subset_tsupport χ hz)
    have he : (fun z => regularPartJoint hΩ hΩb hgraph (z,ξ)) = greenRegularPart hΩ hΩb hgraph ξ hξ :=
      funext (regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ)
    have hd : DifferentiableWithinAt ℝ (fun z => regularPartJoint hΩ hΩb hgraph (z,ξ)) (closure Ω) x := by
      rw [he]
      exact (greenRegularPart_spec hΩ hΩb hgraph ξ hξ).1.differentiableOn (by norm_num) x hx
    convert hd.hasFDerivWithinAt.const_smul (χ ξ) using 1 <;> rfl

/-- The regular-part integral has its genuine integrated spatial derivative
on the entire original closure, including points in the source support. -/
theorem original_regularPart_integral_hasFDerivWithinAt {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ Ω)
    {f : Plane → ℝ} (hf : IntegrableOn f Ω) {x : Plane} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt (fun z => ∫ y in Ω, (χ y * regularPartJoint hΩ hΩb hgraph (z,y))*f y)
      (∫ y in Ω, f y • (χ y • regularPartSpatialDerivative hΩ hΩb hgraph (x,y))) (closure Ω) x := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  obtain ⟨T,S,hT,hTi,hSc,hS,_hu,hpoint,hsub,hnhds⟩ :=
    closed_domain_compact_convex_chart hΩ hgraph hx isOpen_univ (mem_univ x)
  have hTS : T '' S ⊆ closure Ω := fun _ h => (hsub h).1
  have hh := chart_kernel_hasFDerivWithinAt hSc hS T hT (hTi.differentiable one_ne_zero)
    (closedDomainMeasure Ω) ((closedDomain_integrable_iff Ω f).mpr hf)
    (fun z (y : closure Ω) => χ y * regularPartJoint hΩ hΩb hgraph (z,y))
    (fun z (y : closure Ω) => χ y • regularPartSpatialDerivative hΩ hΩb hgraph (z,y))
    (localized_regularPart_continuous hΩ hΩb hgraph hTS χ hχ hs)
    (localized_regularDerivative_continuous hΩ hΩb hgraph hTS χ hχ hs)
    (fun z hz y => (localized_regularPart_hasFDerivWithinAt hΩ hΩb hgraph χ hs (hTS hz) y).mono hTS) hpoint
  have he : (fun z => ∫ y : closure Ω, (χ y * regularPartJoint hΩ hΩb hgraph (z,y))*f y ∂closedDomainMeasure Ω) =
      (fun z => ∫ y in Ω, (χ y * regularPartJoint hΩ hΩb hgraph (z,y))*f y) :=
    funext fun z => closedDomain_integral Ω (fun y => (χ y * regularPartJoint hΩ hΩb hgraph (z,y))*f y)
  have heD := closedDomain_operator_integral Ω
    (fun y => f y • (χ y • regularPartSpatialDerivative hΩ hΩb hgraph (x,y)))
  rw [he,heD] at hh
  exact hh.mono_of_mem_nhdsWithin hnhds

/-- Genuine C1 on the original closure follows from the actual integral
derivative and its proved continuity, with no regularity of f beyond L1. -/
theorem original_regularPart_integral_contDiffOn {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ Ω)
    {f : Plane → ℝ} (hf : IntegrableOn f Ω) :
    ContDiffOn ℝ 1 (fun z => ∫ y in Ω, (χ y * regularPartJoint hΩ hΩb hgraph (z,y))*f y) (closure Ω) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  have hc := compact_vector_kernel_integral_continuous (closedDomainMeasure Ω)
    ((closedDomain_integrable_iff Ω f).mpr hf) _
    (localized_regularDerivative_continuous hΩ hΩb hgraph (Subset.rfl) χ hχ hs)
  have he : (fun x : closure Ω => ∫ y : closure Ω,
        f y • (χ y • regularPartSpatialDerivative hΩ hΩb hgraph (x,y)) ∂closedDomainMeasure Ω) =
      (fun x : closure Ω => ∫ y in Ω, f y • (χ y • regularPartSpatialDerivative hΩ hΩb hgraph (x,y))) :=
    funext fun x => closedDomain_operator_integral Ω
      (fun y => f y • (χ y • regularPartSpatialDerivative hΩ hΩb hgraph (x,y)))
  rw [he] at hc
  have hc' : ContinuousOn (fun x => ∫ y in Ω,
      f y • (χ y • regularPartSpatialDerivative hΩ hΩb hgraph (x,y))) (closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr hc
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞)+1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph)]
  refine ⟨by simp, (fun x => ∫ y in Ω,
    f y • (χ y • regularPartSpatialDerivative hΩ hΩb hgraph (x,y))), ?_, ?_⟩
  · exact contDiffOn_zero.mpr hc'
  · intro x hx
    exact original_regularPart_integral_hasFDerivWithinAt hΩ hΩb hgraph χ hχ hs hf hx

end RadialPower.SignedGreen
