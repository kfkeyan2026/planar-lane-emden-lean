import ProjectionRigidPoisson
import ProjectionFiniteBoundaryH4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
open RadialPower.ProjectionBoundaryRegularity
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem chart_preimage_bounded (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded ((chart e a) ⁻¹' Ω) := by
  apply (hΩ.isCompact_closure.image (chart e a).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨chart e a x, subset_closure hx, (chart e a).symm_apply_apply x⟩

/-- Finite-C4 boundary regularity in arbitrary translated orthogonal coordinates.
The original all-H01 Poisson solution is genuinely transported before the
three-cutoff H4 construction; the geometry is chosen before the source/solution. -/
theorem rigid_finite_C4_uniform_localized_H4 (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω W : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hW : IsOpen W)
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
        ∀ f P : V → ℝ, ContDiff ℝ 2 f → ProjectionWeak.IsH01Poisson Ω f P →
          LocalizedGraphPoisson ((chart e a) ⁻¹' Ω) HalfPlane χ η
            (f ∘ chart e a) (P ∘ chart e a) ∧
          EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' ((chart e a) ⁻¹' Ω)).indicator
              ((P ∘ chart e a) ∘ euclideanGraphLift χ) x)
            ((P ∘ chart e a) ∘ euclideanGraphLift χ)
            (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) ∧
          ∃ wv : DeGiorgi.MemW1pWitness 2
            (fun x => η x*(euclideanGraphLift χ ⁻¹' ((chart e a) ⁻¹' Ω)).indicator
              ((P ∘ chart e a) ∘ euclideanGraphLift χ) x) HalfPlane,
            (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
            ∀ j : Fin 2, ∀ wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane,
              ∀ k : Fin 2, MemW2 (fun x => wj.weakGrad x k) HalfPlane := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hall⟩ :=
    finite_C4_uniform_localized_H4 (hΩ.preimage (chart e a).continuous)
      (chart_preimage_bounded e a hΩb) hW hI hψ hc hbase hgraph
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,?_⟩
  intro f P hf hP
  exact hall (f ∘ chart e a) (P ∘ chart e a) (hf.comp (chart_contDiff e a))
    (isH01Poisson_comp_chart e a hΩ hP)

end RadialPower.ProjectionBoundaryGeometry.Rigid
