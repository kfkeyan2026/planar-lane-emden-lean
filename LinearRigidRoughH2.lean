import SignedGreenRoughBoundaryH2
import ProjectionRigidBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
open RadialPower.ProjectionBoundaryRegularity
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual L2 data give genuine localized H2 in arbitrary orthogonal graph coordinates. -/
theorem rigid_finite_C4_uniform_rough_localized_H2 (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω W : Set V} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W)
    (hgraph : ∀ y ∈ W, chart e a y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ s > 0, Metric.ball c s ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c s) ∧
      χ c = ψ c ∧ ∃ R > 0,
      (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' ((chart e a) ⁻¹' Ω) ↔ x ∈ HalfPlane) ∧
      ∃ r > 0, r < R ∧ ∃ η : V → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        ∀ f P : V → ℝ, MemLp f 2 (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
          LocalizedGraphPoisson ((chart e a) ⁻¹' Ω) HalfPlane χ η
            (f ∘ chart e a) (P ∘ chart e a) ∧
          EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' ((chart e a) ⁻¹' Ω)).indicator
              ((P ∘ chart e a) ∘ euclideanGraphLift χ) x)
            ((P ∘ chart e a) ∘ euclideanGraphLift χ)
            (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) ∧
          ∃ wv : DeGiorgi.MemW1pWitness 2
            (fun x => η x*(euclideanGraphLift χ ⁻¹' ((chart e a) ⁻¹' Ω)).indicator
              ((P ∘ chart e a) ∘ euclideanGraphLift χ) x) HalfPlane,
            ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hall⟩ :=
    SignedGreen.finite_C4_uniform_rough_localized_H2 (hΩ.preimage (chart e a).continuous) hW hI hψ hc hbase hgraph
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,?_⟩
  intro f P hf hP
  exact hall (f ∘ chart e a) (P ∘ chart e a) (hf.comp_measurePreserving (chart_restrict_measurePreserving e a Ω))
    (isH01Poisson_comp_chart e a hΩ hP)


end RadialPower.ProjectionBoundaryGeometry.Rigid
