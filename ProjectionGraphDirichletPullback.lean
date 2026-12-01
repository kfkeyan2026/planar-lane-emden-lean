import ProjectionGraphH01Pullback
import ProjectionGraphLocalExtension
import ProjectionGraphBoundedDomain
import ProjectionSobolevWitnessCongr

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

/-- Actual Sobolev transport for a weak Dirichlet replacement of a global C1
datum. Sobolev membership of the transported replacement is a conclusion. -/
theorem dirichlet_graph_pullback_memW1p {Ω : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {K : ℝ} (hK : ∀ x ∈ euclideanGraphLift ψ ⁻¹' Ω, |deriv ψ (x 0)| ≤ K)
    {u h : EuclideanPlane → ℝ} (hu : ContDiff ℝ 1 u)
    (hh : DeGiorgi.MemH01 (fun x => h x-u x) Ω) :
    DeGiorgi.MemW1p 2 (h ∘ euclideanGraphLift ψ) (euclideanGraphLift ψ ⁻¹' Ω) := by
  let F := euclideanGraphLift ψ
  let S := F ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage (euclideanGraphLift_contDiff hψ).continuous
  have hSb : Bornology.IsBounded S := euclideanGraphLift_preimage_bounded hψ hΩb
  have huS : DeGiorgi.MemW1p 2 (u ∘ F) S :=
    ProjectionWeak.contDiff_one_memW1p_two hS hSb (hu.comp (euclideanGraphLift_contDiff hψ))
  have hhS := h01_graph_pullback_memW1p hΩ hψ hK hh
  let hw := huS.someWitness.add hhS.someWitness
  have he : (fun x => (u ∘ F) x + ((fun y => h y-u y) ∘ F) x) =ᵐ[volume.restrict S]
      (h ∘ F) := by
    filter_upwards [] with x
    simp only [Function.comp_apply]
    ring
  exact (ProjectionWeak.witnessCongrAE hw he).memW1p

/-- The actual weak Dirichlet replacement admits a Sobolev pullback in a
neighborhood of each finite C4 graph-chart coordinate, without an assumed
transformed Sobolev membership or an assumed bound on the graph slope. -/
theorem finite_C4_graph_local_dirichlet_pullback {Ω : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I) {u h : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ 1 u) (hh : DeGiorgi.MemH01 (fun x => h x-u x) Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ I ∧
      IsOpen {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω} ∧
      DeGiorgi.MemW1p 2 (h ∘ euclideanGraphLift ψ)
        {x : EuclideanPlane | x 0 ∈ Metric.ball c r ∧ euclideanGraphLift ψ x ∈ Ω} := by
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
  have hm := dirichlet_graph_pullback_memW1p hΩ hΩb hχ₁ (fun x _ => hK (x 0)) hu hh
  let hw := DeGiorgi.MemW1pWitness.restrict hT hsub hm.someWitness
  have hecomp : (h ∘ euclideanGraphLift χ) =ᵐ[volume.restrict T]
      (h ∘ euclideanGraphLift ψ) := by
    filter_upwards [ae_restrict_mem hT.measurableSet] with x hx
    simp only [Function.comp_apply,hlift x hx.1]
  exact ⟨r,hr,hrI,hT,(ProjectionWeak.witnessCongrAE hw hecomp).memW1p⟩

end RadialPower.ProjectionBoundaryGeometry
