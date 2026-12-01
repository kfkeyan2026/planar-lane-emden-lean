import AnnulusNonuniquenessRotation
import NormalizedBoundaryOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AnnulusNonuniqueness
open NormalizedBoundary

variable {D : Domain} (e : Plane ≃ₗᵢ[ℝ] Plane)
    (he : ∀x,x∈D.region ↔ e x∈D.region)
include e he

/-- The actual rotation restricted to the original compact closure. -/
def closureSymmetry : closure D.region ≃ₜ closure D.region where
  toFun x := ⟨e x,symmetry_closure_maps e he x.property⟩
  invFun x := ⟨e.symm x,symmetry_closure_maps e.symm (symmetry_inverse_mem e he) x.property⟩
  left_inv x := by apply Subtype.ext; exact e.symm_apply_apply x
  right_inv x := by apply Subtype.ext; exact e.apply_symm_apply x
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- A literal change of variables for every measurable closure subset. -/
theorem power_integral_symmetry_set (w : Plane→ℝ) (b : ℝ) (S : Set (closure D.region)) :
    (∫x in (Subtype.val '' S)∩D.region,(w (e x))^b) =
      ∫x in (Subtype.val '' ((closureSymmetry e he).symm ⁻¹' S))∩D.region,(w x)^b := by
  have hs : e '' ((Subtype.val '' S)∩D.region) =
      (Subtype.val '' ((closureSymmetry e he).symm ⁻¹' S))∩D.region := by
    ext x
    constructor
    · rintro ⟨y,⟨⟨z,hz,rfl⟩,hy⟩,rfl⟩
      refine ⟨⟨closureSymmetry e he z,?_,rfl⟩,(he z).mp hy⟩
      simpa only [mem_preimage,Homeomorph.symm_apply_apply] using hz
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      refine ⟨e.symm z,⟨⟨(closureSymmetry e he).symm z,hz,rfl⟩,
        (symmetry_inverse_mem e he z).mp hy⟩,e.apply_symm_apply z⟩
  rw [←hs]
  exact (e.measurePreserving.setIntegral_image_emb e.toHomeomorph.measurableEmbedding
    (fun x=>(w x)^b) ((Subtype.val '' S)∩D.region)).symm

/-- Every normalized positive power is pushed forward by the inverse physical
rotation. The identity concerns the genuine closure probability measure. -/
theorem domain_power_probability_pullback {w : Plane→ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    {b : ℝ} (hb : 0<b) :
    domainPowerClosureProbability D (fun x=>w (e x))
        (hw.comp e.continuous.continuousOn (symmetry_closure_maps e he))
        (fun x hx=>hpos (e x) ((he x).mp hx)) b hb =
      (domainPowerClosureProbability D w hw hpos b hb).map
        (closureSymmetry e he).symm.continuous.measurable.aemeasurable := by
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro S hS
  apply NNReal.coe_injective
  rw [ProbabilityMeasure.map_apply _ _ hS]
  change (domainPowerClosureProbability D (fun x=>w (e x)) _ _ b hb : Measure _).real S =
    (domainPowerClosureProbability D w hw hpos b hb : Measure _).real
      ((closureSymmetry e he).symm ⁻¹' S)
  rw [domainPowerClosureProbability_real_apply D _ _ hb hS,
    domainPowerClosureProbability_real_apply D hw hpos hb
      ((closureSymmetry e he).symm.continuous.measurable hS)]
  rw [power_integral_symmetry_set e he w b S,
    (symmetry_preserves_domain e he).integral_comp e.toHomeomorph.measurableEmbedding
      (fun x=>(w x)^b)]

/-- Both original PDE components have the same exact pushforward formula,
for every positive real power. -/
theorem solution_power_probability_pullback {p q : ℝ} (Z : Solution D p q)
    {w : Plane→ℝ} (hw : w=Z.u ∨ w=Z.v) {b : ℝ} (hb : 0<b) :
    domainPowerClosureProbability D (fun x=>w (e x))
      ((solution_component_continuous Z hw).comp e.continuous.continuousOn (symmetry_closure_maps e he))
      (fun x hx=>solution_component_positive Z hw (e x) ((he x).mp hx)) b hb =
    (solutionPowerClosureProbability Z w hw b hb).map
      (closureSymmetry e he).symm.continuous.measurable.aemeasurable :=
  domain_power_probability_pullback e he (solution_component_continuous Z hw)
    (solution_component_positive Z hw) hb

end PlanarPDE.AnnulusNonuniqueness
