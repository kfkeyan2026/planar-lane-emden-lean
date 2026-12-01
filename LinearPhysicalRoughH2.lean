import LinearGraphW2
import LinearRigidRoughH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A chart H2 cutoff that agrees with the original solution returns genuine
physical-coordinate H2 on the actual original-domain patch. -/
theorem graph_H2_returns_original_patch (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} (hΩ : IsOpen Ω) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {c₀ : E} {r R : ℝ} (hrR : r ≤ R)
    (hdom : ∀ x ∈ ball c₀ R,
      orientedGraphChart e a (hχ.of_le (by norm_num)) x ∈ Ω ↔ x ∈ ProjectionBoundaryRegularity.UpperHalfPlane)
    {v P : E → ℝ} (hv : MemW2 v ProjectionBoundaryRegularity.UpperHalfPlane)
    (he : EqOn v (P ∘ orientedGraphChart e a (hχ.of_le (by norm_num)))
      (ball c₀ r ∩ ProjectionBoundaryRegularity.UpperHalfPlane)) :
    MemW2 P (Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) '' ball c₀ r)) := by
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  have hhalf : IsOpen ProjectionBoundaryRegularity.UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hU : IsOpen (Ω ∩ (T '' ball c₀ r)) := hΩ.inter (T.isOpenMap _ isOpen_ball)
  have hsub : Ω ∩ (T '' ball c₀ r) ⊆ T.symm ⁻¹' ProjectionBoundaryRegularity.UpperHalfPlane := by
    rintro y ⟨hy, x, hx, rfl⟩
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using
      (hdom x (ball_subset_ball hrR hx)).mp hy
  have hret := memW2_mono_domain hU hsub (memW2_oriented_graph_return e a hhalf hχ hc hv)
  apply hret.congr_ae
  apply (show EqOn (v ∘ T.symm) P (Ω ∩ (T '' ball c₀ r)) from ?_).aeEq_restrict hU.measurableSet
  rintro y ⟨hy, x, hx, rfl⟩
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using
    he ⟨hx, (hdom x (ball_subset_ball hrR hx)).mp hy⟩

/-- Actual L2 forcing gives physical H2 up to an arbitrary finite-C4 boundary
chart. The patch geometry is selected before the forcing and solution. -/
theorem finite_C4_original_boundary_H2_patch
    (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω W : Set E} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W)
    (hgraph : ∀ y ∈ W, Rigid.chart e a y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ U : Set E, IsOpen U ∧
      Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) ∈ U ∧
      ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P → MemW2 P (Ω ∩ U) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hall⟩ :=
    Rigid.rigid_finite_C4_uniform_rough_localized_H2 e a hΩ hW hI hψ hc hbase hgraph
  let c₀ := coordinatesToPlane (c,0)
  let hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  let T := orientedGraphChart e a (hχ2.of_le (by norm_num))
  have hcenter : T c₀ = Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) := by
    apply congrArg (Rigid.chart e a)
    ext i
    fin_cases i
    · rfl
    · change 0 + χ c = 0 + ψ c
      rw [heqc]
  refine ⟨T '' ball c₀ r, T.isOpenMap _ isOpen_ball,
    ⟨c₀, mem_ball_self hr, hcenter⟩, ?_⟩
  intro f P hf hP
  obtain ⟨_, hagree, w, hw⟩ := hall f P hf hP
  exact graph_H2_returns_original_patch e a hΩ hχ2 hχc hrR.le hlocal ⟨w, hw⟩ hagree

end RadialPower.ProjectionBoundaryGeometry
