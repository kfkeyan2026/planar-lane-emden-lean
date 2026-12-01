import ProjectionGraphWeakLocalization
import ProjectionGraphLocalExtension
import ProjectionSobolevWitnessCongr

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

/-- A finite local C4 graph chart gives an actual local W1,2 pullback and
its true variable-coefficient Poisson equation on the original graph. -/
theorem finite_C4_graph_local_weak_poisson {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I) {f P : EuclideanPlane → ℝ}
    (hP : ProjectionWeak.IsH01Poisson Ω f P) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ I ∧
      IsOpen {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω} ∧
      ∃ hv : DeGiorgi.MemW1pWitness 2 (P ∘ euclideanGraphLift ψ)
        {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω},
        GraphWeakEquation
          {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω}
          (fun x => deriv ψ (x 0)) (fun x => f (euclideanGraphLift ψ x)) hv.weakGrad := by
  obtain ⟨r,hr,hrI,χ,hχ,he,K,_,hK⟩ := finite_C4_graph_local_extension hI hψ hc
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hlift (x : EuclideanPlane) (hx : x 0 ∈ Metric.ball c r) :
      euclideanGraphLift χ x = euclideanGraphLift ψ x := by
    ext i
    fin_cases i
    · rfl
    · change x 1 + χ (x 0) = x 1 + ψ (x 0)
      rw [he hx]
  let T := {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω}
  have hT_eq : T = {x : EuclideanPlane | x 0 ∈ Metric.ball c r} ∩
      euclideanGraphLift χ ⁻¹' Ω := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨hx,by simpa only [mem_preimage,hlift x hx] using hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨hx,by simpa only [mem_preimage,hlift x hx] using hy⟩
  have hT : IsOpen T := by
    rw [hT_eq]
    exact (Metric.isOpen_ball.preimage (EuclideanSpace.proj 0).continuous).inter
      (hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous)
  have hsub : T ⊆ euclideanGraphLift χ ⁻¹' Ω := by
    rw [hT_eq]
    exact inter_subset_right
  obtain ⟨_,hv,hweak⟩ := graph_weak_poisson_pullback hΩ hχ₁ (fun x _ => hK (x 0)) hP
  let hvR := DeGiorgi.MemW1pWitness.restrict hT hsub hv
  have hecomp : (P ∘ euclideanGraphLift χ) =ᵐ[volume.restrict T]
      (P ∘ euclideanGraphLift ψ) := by
    filter_upwards [ae_restrict_mem hT.measurableSet] with x hx
    simp only [Function.comp_apply,hlift x hx.1]
  let hvT := ProjectionWeak.witnessCongrAE hvR hecomp
  have hEqfull : GraphWeakEquation (euclideanGraphLift χ ⁻¹' Ω)
      (fun x => deriv χ (x 0)) (fun x => f (euclideanGraphLift χ x)) hv.weakGrad := hweak
  have hEqT := hEqfull.restrict (hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous) hsub
  have hslope : EqOn (fun x : EuclideanPlane => deriv χ (x 0)) (fun x => deriv ψ (x 0)) T := by
    intro x hx
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.1] with y hy
    exact he hy
  have hsource : EqOn (fun x => f (euclideanGraphLift χ x)) (fun x => f (euclideanGraphLift ψ x)) T := by
    intro x hx
    change f (euclideanGraphLift χ x) = f (euclideanGraphLift ψ x)
    rw [hlift x hx.1]
  refine ⟨r,hr,hrI,hT,hvT,?_⟩
  change GraphWeakEquation T (fun x => deriv ψ (x 0))
    (fun x => f (euclideanGraphLift ψ x)) hv.weakGrad
  exact hEqT.congr_on hT hslope hsource (fun _ _ => rfl)

end RadialPower.ProjectionBoundaryGeometry
