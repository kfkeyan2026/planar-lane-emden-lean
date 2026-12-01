import LinearRigidRoughH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem local_graph_uniform_rough_H2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {c0 : EuclideanPlane} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ ball c0 R, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) :
    ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball c0 R ∧
      EqOn η (fun _ => 1) (ball c0 r) ∧
      ∀ f P : EuclideanPlane → ℝ, MemLp f 2 (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
        LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
        EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x)
          (P ∘ euclideanGraphLift χ) (ball c0 r ∩ HalfPlane) ∧
        ∃ wv : DeGiorgi.MemW1pWitness 2
          (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
          ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane := by
  let β : ContDiffBump c0 := ⟨R/4,R/2,by positivity,by linarith⟩
  have hβs : tsupport β ⊆ ball c0 R := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (show β.rOut < R by change R/2 < R; linarith)
  have hβ1 : EqOn (β : EuclideanPlane → ℝ) (fun _ => 1) (ball c0 (R/4)) := by
    intro x hx
    exact β.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  refine ⟨R/4,by positivity,by linarith,β,β.contDiff,β.hasCompactSupport,hβs,hβ1,?_⟩
  intro f P hf hP
  have hinner : LocalizedGraphPoisson Ω HalfPlane χ β f P :=
    SignedGreen.rough_localized_graph_poisson hΩ hT (hχ.of_le (by norm_num)) hχc
      β.contDiff β.hasCompactSupport (fun x hx => hlocal x (hβs hx)) hf hP
  refine ⟨hinner,?_,localized_graph_poisson_H2 hΩ (hχ.of_le (by norm_num)) hχc
    (β.contDiff.of_le (by norm_cast)) β.hasCompactSupport hinner⟩
  intro x hx
  have hxR : x ∈ ball c0 R := ball_subset_ball (by linarith : R/4 ≤ R) hx.1
  change β x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x = _
  rw [hβ1 hx.1,indicator_of_mem ((hlocal x hxR).mpr hx.2),one_mul]


end RadialPower.ProjectionBoundaryGeometry
