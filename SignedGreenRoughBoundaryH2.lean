import SignedGreenRoughGraphPoisson
import SignedGreenRoughPoissonEnergy
import ProjectionLocalizedGraphH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RadialPower.SignedGreen
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The finite C4 boundary geometry is selected before the rough forcing and
the actual original-domain solution. L2 data genuinely yield localized H2.
This statement does not assert continuity of the resulting gradient. -/
theorem finite_C4_uniform_rough_localized_H2 {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V, y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ s > 0, Metric.ball c s ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c s) ∧
      χ c = ψ c ∧ ∃ R > 0,
      (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) ∧
      ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        ∀ f P : EuclideanPlane → ℝ, MemLp f 2 (volume.restrict Ω) →
          ProjectionWeak.IsH01Poisson Ω f P →
          LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
          EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator
              (P ∘ euclideanGraphLift χ) x) (P ∘ euclideanGraphLift χ)
            (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) ∧
          ∃ wv : DeGiorgi.MemW1pWitness 2
            (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator
              (P ∘ euclideanGraphLift χ) x) HalfPlane,
            ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hzero⟩ :=
    finite_C4_uniform_boundary_cutoff hΩ hV hI hψ hc hbase hgraph
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,?_⟩
  intro f P hf hP
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hlocalP := rough_localized_graph_poisson hΩ hT (hχ.of_le (by norm_num)) hχc
    hη hηc (fun x hx => hlocal x (hηs hx)) hf hP
  exact ⟨hlocalP,(hzero P hP.1).2,
    localized_graph_poisson_H2 hΩ (hχ.of_le (by norm_num)) hχc
      (hη.of_le (by norm_cast)) hηc hlocalP⟩

end RadialPower.SignedGreen
