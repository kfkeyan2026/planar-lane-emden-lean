import ProjectionGraphWeakCalculus
import ProjectionGraphH01Preservation
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

/-- Actual graph pullback of the variational Dirichlet Poisson equation.
The transformed H01 membership, weak gradient, integrability and equation
are all conclusions from the original genuine variational solution. -/
theorem graph_weak_poisson_pullback {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ x ∈ euclideanGraphLift ψ ⁻¹' Ω, |deriv ψ (x 0)| ≤ K)
    {f P : EuclideanPlane → ℝ} (hP : ProjectionWeak.IsH01Poisson Ω f P) :
    DeGiorgi.MemH01 (P ∘ euclideanGraphLift ψ) (euclideanGraphLift ψ ⁻¹' Ω) ∧
    ∃ hv : DeGiorgi.MemW1pWitness 2 (P ∘ euclideanGraphLift ψ) (euclideanGraphLift ψ ⁻¹' Ω),
      ∀ φ : EuclideanPlane → ℝ, DeGiorgi.IsSmoothTestOn (euclideanGraphLift ψ ⁻¹' Ω) φ →
        IntegrableOn (fun x => f (euclideanGraphLift ψ x)*φ x) (euclideanGraphLift ψ ⁻¹' Ω) ∧
        IntegrableOn (fun x =>
          euclideanGraphEnergy (deriv ψ (x 0)) (hv.weakGrad x) (DeGiorgi.smoothGradField φ x))
          (euclideanGraphLift ψ ⁻¹' Ω) ∧
        (∫ x in euclideanGraphLift ψ ⁻¹' Ω,
          euclideanGraphEnergy (deriv ψ (x 0)) (hv.weakGrad x) (DeGiorgi.smoothGradField φ x)) =
          ∫ x in euclideanGraphLift ψ ⁻¹' Ω, f (euclideanGraphLift ψ x)*φ x := by
  refine ⟨h01_graph_pullback_memH01 hΩ hψ hK hP.1,?_⟩
  obtain ⟨hw,hv,hgrad⟩ := h01_graph_pullback_exists_witness hΩ hψ hK hP.1
  refine ⟨hv,?_⟩
  intro φ hφ
  let F := euclideanGraphLift ψ
  let G := euclideanGraphFlatten ψ
  let S := F ⁻¹' Ω
  let t := φ ∘ G
  have hφ₁ : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_cast)
  have ht₁ : ContDiff ℝ 1 t := hφ₁.comp (euclideanGraphFlatten_contDiff hψ)
  have htc : HasCompactSupport t := by
    change HasCompactSupport (φ ∘ euclideanGraphFlatten ψ)
    rw [euclideanGraphFlatten_eq_lift_neg]
    exact euclideanGraphLift_compact_comp hψ.neg hφ.2.1
  have htS : tsupport t ⊆ Ω := by
    intro y hy
    have hg : G y ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (euclideanGraphFlatten_contDiff hψ).continuous hy
    have hs : F (G y) ∈ Ω := hφ.2.2 hg
    simpa only [F,G,(euclideanGraphLift_inverse ψ).2 y] using hs
  have ht01 := compactC1_memH01 hΩ ht₁ htc htS
  let htw := compactC1Witness hΩ ht₁ htc
  have horig := hP.2 hw t ht01 htw
  have hmp : MeasurePreserving F (volume.restrict S) (volume.restrict Ω) :=
    euclideanGraphLift_restrict_measurePreserving hψ hΩ.measurableSet
  have hme : MeasurableEmbedding F := (euclideanGraphHomeomorph hψ).measurableEmbedding
  have htest (x : EuclideanPlane) : t (F x) = φ x := by
    change φ (euclideanGraphFlatten ψ (euclideanGraphLift ψ x)) = φ x
    rw [(euclideanGraphLift_inverse ψ).1 x]
  have hsint : IntegrableOn (fun x => f (F x)*φ x) S := by
    have hi := hmp.integrable_comp_of_integrable horig.1
    have he : (fun y => f y*t y) ∘ F = (fun x => f (F x)*φ x) := by
      funext x
      simp only [Function.comp_apply,htest]
    rw [he] at hi
    exact hi
  have henergy (x : EuclideanPlane) :
      euclideanGraphEnergy (deriv ψ (x 0)) (hv.weakGrad x) (DeGiorgi.smoothGradField φ x) =
        ⟪hw.weakGrad (F x),htw.weakGrad (F x)⟫_ℝ := by
    rw [hgrad x]
    exact euclideanGraphEnergy_gradient_identity hψ hφ₁ hw.weakGrad x
  have hiOrig : IntegrableOn (fun y => ⟪hw.weakGrad y,htw.weakGrad y⟫_ℝ) Ω := by
    apply (hw.weakGrad_memLp.norm.integrable_mul htw.weakGrad_memLp.norm).mono'
      (hw.weakGrad_memLp.aestronglyMeasurable.inner htw.weakGrad_memLp.aestronglyMeasurable)
    exact Eventually.of_forall (fun y => norm_inner_le_norm (hw.weakGrad y) (htw.weakGrad y))
  have hiEnergy : IntegrableOn (fun x =>
      euclideanGraphEnergy (deriv ψ (x 0)) (hv.weakGrad x) (DeGiorgi.smoothGradField φ x)) S :=
    (hmp.integrable_comp_of_integrable hiOrig).congr (Eventually.of_forall (fun x => (henergy x).symm))
  refine ⟨hsint,hiEnergy,?_⟩
  calc
    (∫ x in S, euclideanGraphEnergy (deriv ψ (x 0)) (hv.weakGrad x) (DeGiorgi.smoothGradField φ x)) =
        ∫ x in S, ⟪hw.weakGrad (F x),htw.weakGrad (F x)⟫_ℝ := by
      apply integral_congr_ae
      exact Eventually.of_forall henergy
    _ = ∫ x in Ω, ⟪hw.weakGrad x,htw.weakGrad x⟫_ℝ :=
      hmp.integral_comp hme (fun y => ⟪hw.weakGrad y,htw.weakGrad y⟫_ℝ)
    _ = ∫ x in Ω, f x*t x := horig.2
    _ = ∫ x in S, f (F x)*t (F x) :=
      (hmp.integral_comp hme (fun y => f y*t y)).symm
    _ = ∫ x in S, f (F x)*φ x := by simp_rw [htest]

end RadialPower.ProjectionBoundaryGeometry
