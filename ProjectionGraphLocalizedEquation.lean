import ProjectionCutoffVariationalTransfer
import ProjectionGraphVariationalPullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

/-- Literal localized variational statement with the actual graph coefficient,
actual Sobolev witnesses, and the exact scalar/vector cutoff forcing. -/
def LocalizedGraphPoisson (Ω T : Set EuclideanPlane) (χ : ℝ → ℝ)
    (η f P : EuclideanPlane → ℝ) : Prop :=
  let S := euclideanGraphLift χ ⁻¹' Ω
  let U := P ∘ euclideanGraphLift χ
  let A := graphCoefficientField χ
  let fS := f ∘ euclideanGraphLift χ
  let v := fun x => η x*S.indicator U x
  DeGiorgi.MemH01 U S ∧ DeGiorgi.MemH01 v T ∧
    ∃ wu : DeGiorgi.MemW1pWitness 2 U S,
    ∃ wv : DeGiorgi.MemW1pWitness 2 v T,
      (∀ x, wv.weakGrad x = η x • S.indicator wu.weakGrad x +
        S.indicator U x • DeGiorgi.smoothGradField η x) ∧
      MemLp (cutoffFlux S A U η) 2 volume ∧
      MemLp (cutoffForcing S A wu.weakGrad fS η) 2 volume ∧
      ∀ φ : EuclideanPlane → ℝ, DeGiorgi.MemH01 φ T →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ T,
          IntegrableOn (fun x => ⟪A x (wv.weakGrad x),wφ.weakGrad x⟫_ℝ) T ∧
          IntegrableOn (fun x => ⟪cutoffFlux S A U η x,wφ.weakGrad x⟫_ℝ) T ∧
          IntegrableOn (fun x => cutoffForcing S A wu.weakGrad fS η x*φ x) T ∧
          (∫ x in T, ⟪A x (wv.weakGrad x),wφ.weakGrad x⟫_ℝ) =
            (∫ x in T, ⟪cutoffFlux S A U η x,wφ.weakGrad x⟫_ℝ) +
              ∫ x in T, cutoffForcing S A wu.weakGrad fS η x*φ x

/-- The original genuine Dirichlet Poisson equation supplies the literal
localized equation. No transformed membership, coefficient bound, source L2
certificate, or transformed PDE is an input. -/
theorem compact_C2_localized_graph_poisson {Ω T : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hT : IsOpen T)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hdom : ∀ x ∈ tsupport η, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ T)
    {f P : EuclideanPlane → ℝ} (hf : Continuous f) (hP : ProjectionWeak.IsH01Poisson Ω f P) :
    LocalizedGraphPoisson Ω T χ η f P := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous
  obtain ⟨M,_,_,_,_,hbA,hLip,_⟩ := compact_C2_graph_coefficient_bounds hχ hc
  obtain ⟨hu,wu,hweak⟩ := compact_C2_graph_variational_poisson_pullback hΩ hΩb hχ hc hf hP
  have hsource : MemLp (fun x => f (euclideanGraphLift χ x)) 2
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
    (ProjectionWeak.continuous_memLp_two_bounded hΩ hΩb hf).comp_measurePreserving
      (euclideanGraphLift_restrict_measurePreserving hχ₁ hΩ.measurableSet)
  obtain ⟨hv,wv,hgrad,hF,hg,heq⟩ := compact_cutoff_variational_poisson_transfer
    hS hT hLip.continuous (M := M) hbA hu wu hsource hη hηc hdom
      (fun φ hφ wφ => (hweak φ hφ wφ).2.2)
  exact ⟨hu,hv,wu,wv,hgrad,hF,hg,heq⟩

end RadialPower.ProjectionBoundaryGeometry
