import ProjectionGraphLocalizedEquation
import ProjectionGraphH2
import ProjectionGraphCutoffFluxW12

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace RadialPower.SignedGreen
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity

/-- Genuine L2 forcing suffices for all-test graph transport. No continuity of
the original forcing is used; its actual L2 norm is transported by the graph's
proved measure-preserving map. -/
theorem rough_graph_variational_pullback {Ω : Set EuclideanPlane}
    (hΩ : IsOpen Ω) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {f P : EuclideanPlane → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hP : ProjectionWeak.IsH01Poisson Ω f P) :
    DeGiorgi.MemH01 (P ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω) ∧
    ∃ hu : DeGiorgi.MemW1pWitness 2 (P ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω),
      ∀ v : EuclideanPlane → ℝ, DeGiorgi.MemH01 v (euclideanGraphLift χ ⁻¹' Ω) →
        ∀ hv : DeGiorgi.MemW1pWitness 2 v (euclideanGraphLift χ ⁻¹' Ω),
          IntegrableOn (fun x => f (euclideanGraphLift χ x)*v x) (euclideanGraphLift χ ⁻¹' Ω) ∧
          IntegrableOn (fun x => ⟪graphCoefficientField χ x (hu.weakGrad x),hv.weakGrad x⟫_ℝ)
            (euclideanGraphLift χ ⁻¹' Ω) ∧
          (∫ x in euclideanGraphLift χ ⁻¹' Ω,
            ⟪graphCoefficientField χ x (hu.weakGrad x),hv.weakGrad x⟫_ℝ) =
            ∫ x in euclideanGraphLift χ ⁻¹' Ω, f (euclideanGraphLift χ x)*v x := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨K,_,hK,_,_⟩ := compact_C2_graph_slope_control hχ hc
  obtain ⟨hzero,hu,htest⟩ := graph_weak_poisson_pullback hΩ hχ₁ (fun x _ => hK (x 0)) hP
  obtain ⟨M,_,_,_,_,hM,hL,_⟩ := compact_C2_graph_coefficient_bounds hχ hc
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous
  have hsource : MemLp (fun x => f (euclideanGraphLift χ x)) 2
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
    hf.comp_measurePreserving
      (euclideanGraphLift_restrict_measurePreserving hχ₁ hΩ.measurableSet)
  refine ⟨hzero,hu,?_⟩
  apply clm_l2_forcing_extends_to_h01 hS hL.continuous (fun x _ => hM x) hsource hu
  intro φ hφ
  simpa only [graphCoefficientField,graphCoefficientCLM_inner_eq_graphEnergy] using (htest φ hφ).2.2

/-- The actual cutoff equation, including transformed source integrability,
holds for rough L2 data. The cutoff support condition creates the legitimate
zero trace; no artificial side-boundary zero trace is assumed. -/
theorem rough_localized_graph_poisson {Ω T : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hT : IsOpen T)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hdom : ∀ x ∈ tsupport η, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ T)
    {f P : EuclideanPlane → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hP : ProjectionWeak.IsH01Poisson Ω f P) :
    LocalizedGraphPoisson Ω T χ η f P := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous
  obtain ⟨M,_,_,_,_,hbA,hLip,_⟩ := compact_C2_graph_coefficient_bounds hχ hc
  obtain ⟨hu,wu,hweak⟩ := rough_graph_variational_pullback hΩ hχ hc hf hP
  have hsource : MemLp (fun x => f (euclideanGraphLift χ x)) 2
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
    hf.comp_measurePreserving
      (euclideanGraphLift_restrict_measurePreserving hχ₁ hΩ.measurableSet)
  obtain ⟨hv,wv,hgrad,hF,hg,heq⟩ := compact_cutoff_variational_poisson_transfer
    hS hT hLip.continuous (M := M) hbA hu wu hsource hη hηc hdom
      (fun φ hφ wφ => (hweak φ hφ wφ).2.2)
  exact ⟨hu,hv,wu,wv,hgrad,hF,hg,heq⟩

end RadialPower.SignedGreen
