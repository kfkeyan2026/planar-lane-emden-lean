import ProjectionGraphH01Pullback
import ProjectionGraphLocalExtension
import ProjectionSobolevWitnessCongr

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

/-- A genuine local Sobolev pullback by any finite C4 graph chart. The
bounded slope needed in the approximation argument is derived by localization. -/
theorem finite_C4_graph_local_h01_pullback {Ω : Set EuclideanPlane}
    (hΩ : IsOpen Ω) {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) {c : ℝ} (hc : c ∈ I)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ I ∧
      IsOpen {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω} ∧
      ∃ (hw : DeGiorgi.MemW1pWitness 2 u Ω)
        (hv : DeGiorgi.MemW1pWitness 2 (u ∘ euclideanGraphLift ψ)
          {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω}),
        ∀ x, x 0 ∈ Metric.ball c r → euclideanGraphLift ψ x ∈ Ω →
          hv.weakGrad x = euclideanPullbackGradient ψ hw.weakGrad x := by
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
  obtain ⟨hw,hv,hgrad⟩ := h01_graph_pullback_exists_witness hΩ hχ₁
    (fun x _ => hK (x 0)) hu
  let hvR := DeGiorgi.MemW1pWitness.restrict hT hsub hv
  have hecomp : (u ∘ euclideanGraphLift χ) =ᵐ[volume.restrict T]
      (u ∘ euclideanGraphLift ψ) := by
    filter_upwards [ae_restrict_mem hT.measurableSet] with x hx
    simp only [Function.comp_apply,hlift x hx.1]
  let hvT := ProjectionWeak.witnessCongrAE hvR hecomp
  refine ⟨r,hr,hrI,hT,hw,hvT,?_⟩
  intro x hx _
  change hv.weakGrad x = _
  rw [hgrad x]
  have hder : deriv χ (x 0) = deriv ψ (x 0) := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact he hy
  ext i
  fin_cases i
  · change hw.weakGrad (euclideanGraphLift χ x) 0 +
      deriv χ (x 0)*hw.weakGrad (euclideanGraphLift χ x) 1 = _
    rw [hlift x hx,hder]
    rfl
  · change hw.weakGrad (euclideanGraphLift χ x) 1 = _
    rw [hlift x hx]
    rfl

end RadialPower.ProjectionBoundaryGeometry
