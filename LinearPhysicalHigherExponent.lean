import LinearRigidHigherExponent
import LinearHigherWitnessRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine chart derivatives return to the same physical representative on
the actual original-domain patch, preserving both weak orders. -/
theorem graph_higher_returns_original_patch (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} (hΩ : IsOpen Ω) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {c₀ : E} {r R : ℝ} (hrR : r ≤ R)
    (hdom : ∀ x ∈ ball c₀ R,
      orientedGraphChart e a (hχ.of_le (by norm_num)) x ∈ Ω ↔ x ∈ ProjectionBoundaryRegularity.UpperHalfPlane)
    {v P : E → ℝ} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 v ProjectionBoundaryRegularity.UpperHalfPlane)
    (hw : SecondWitnessAtExponent p w)
    (he : EqOn v (P ∘ orientedGraphChart e a (hχ.of_le (by norm_num)))
      (ball c₀ r ∩ ProjectionBoundaryRegularity.UpperHalfPlane)) :
    ∃ wP : DeGiorgi.MemW1pWitness 2 P
      (Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) '' ball c₀ r)),
      SecondWitnessAtExponent p wP := by
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  have hhalf : IsOpen ProjectionBoundaryRegularity.UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hU : IsOpen (Ω ∩ (T '' ball c₀ r)) := hΩ.inter (T.isOpenMap _ isOpen_ball)
  have hsub : Ω ∩ (T '' ball c₀ r) ⊆ T.symm ⁻¹' ProjectionBoundaryRegularity.UpperHalfPlane := by
    rintro y ⟨hy,x,hx,rfl⟩
    simpa only [mem_preimage,Homeomorph.symm_apply_apply] using
      (hdom x (ball_subset_ball hrR hx)).mp hy
  obtain ⟨wR,hR⟩ := exists_oriented_graph_return_secondAtExponent e a hhalf hχ hc w hw
  have hE : EqOn (v ∘ T.symm) P (Ω ∩ (T '' ball c₀ r)) := by
    rintro y ⟨hy,x,hx,rfl⟩
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using
      he ⟨hx,(hdom x (ball_subset_ball hrR hx)).mp hy⟩
  let wS := wR.restrict hU hsub
  have hS := secondWitnessAtExponent_restrict hU hsub wR hR
  exact ⟨sobolevRepresentativeWitness wS (hE.aeEq_restrict hU.measurableSet),
    secondWitnessAtExponent_congr_ae wS hS (hE.aeEq_restrict hU.measurableSet)⟩

end RadialPower.ProjectedLinear

