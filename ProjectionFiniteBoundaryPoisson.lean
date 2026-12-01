import ProjectionGraphLocalizedEquation
import ProjectionUniformBoundaryLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Fixed geometry for every actual Dirichlet Poisson solution at a finite-C4
boundary chart. The genuine half-plane equation and cutoff traces are proved;
the original graph and specified boundary point are retained explicitly. -/
theorem finite_C4_uniform_localized_poisson {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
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
        ∀ f P : EuclideanPlane → ℝ, Continuous f → ProjectionWeak.IsH01Poisson Ω f P →
          LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
          EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator
              (P ∘ euclideanGraphLift χ) x) (P ∘ euclideanGraphLift χ)
            (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hzero⟩ :=
    finite_C4_uniform_boundary_cutoff hΩ hV hI hψ hc hbase hgraph
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,?_⟩
  intro f P hf hP
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  refine ⟨compact_C2_localized_graph_poisson hΩ hΩb hT (hχ.of_le (by norm_num)) hχc
    hη hηc (fun x hx => hlocal x (hηs hx)) hf hP,(hzero P hP.1).2⟩

end RadialPower.ProjectionBoundaryGeometry
