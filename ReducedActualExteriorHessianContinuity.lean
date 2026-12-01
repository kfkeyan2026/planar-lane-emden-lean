import ReducedSpatialDerivativeOperatorContinuity
import ReducedHessianHolderBridge

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ReducedC1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The existing uniform actual C2-Holder estimates and the actual continuous
closed gradient family imply joint Hessian continuity, on any local ball
that remains outside the moving cores. No Hessian parameter premise is used. -/
theorem actual_exterior_hessian_joint_continuousAt {T : Type*} [TopologicalSpace T]
    {N : ℕ} {Ω : Set Plane} {S : Set T} {t₀ : T} {x₀ : Plane}
    (hS : S∈𝓝 t₀) {r r₀ α A : ℝ} (hr : 0<r) (hA : 0≤A) (hα : 0<α)
    (ξ : T → Fin N → Plane) (u v : T → Plane → ℝ)
    (GU GV : T → closure Ω →ᵇ (Plane →L[ℝ] ℝ))
    (hGU : ContinuousOn GU S) (hGV : ContinuousOn GV S)
    (heU : ∀ t∈S,∀ x:Plane,∀ hx:x∈Ω,GU t ⟨x,subset_closure hx⟩=fderiv ℝ (u t) x)
    (heV : ∀ t∈S,∀ x:Plane,∀ hx:x∈Ω,GV t ⟨x,subset_closure hx⟩=fderiv ℝ (v t) x)
    (hjets : ∀ t∈S,NonlinearFixedPoint.ActualExteriorC2Bound Ω (ξ t) r₀ α (u t) (v t) A)
    (hball : ball x₀ (2*r)⊆Ω)
    (hfar : ∀ t∈S,∀ x∈ball x₀ (2*r),∀ i,r₀≤‖x-ξ t i‖) :
    ContinuousAt (fun z:T×Plane => fderiv ℝ (fderiv ℝ (u z.1)) z.2) (t₀,x₀) ∧
    ContinuousAt (fun z:T×Plane => fderiv ℝ (fderiv ℝ (v z.1)) z.2) (t₀,x₀) := by
  have hcontinuous (w : T → Plane → ℝ) (G : T → closure Ω →ᵇ (Plane →L[ℝ] ℝ))
      (hG : ContinuousOn G S)
      (he : ∀ t∈S,∀ x:Plane,∀ hx:x∈Ω,G t ⟨x,subset_closure hx⟩=fderiv ℝ (w t) x) :
      ContinuousOn (fun z:T×Plane => fderiv ℝ (w z.1) z.2) (S×ˢball x₀ (2*r)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ht : Continuous (fun z:S×ˢball x₀ (2*r) => (z:T×Plane).1) :=
      continuous_fst.comp continuous_subtype_val
    have hx : Continuous (fun z:S×ˢball x₀ (2*r) =>
        (⟨(z:T×Plane).2,subset_closure (hball z.property.2)⟩ : closure Ω)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hh := (hG.comp_continuous ht (fun z => z.property.1)).eval hx
    exact hh.congr (fun z => he _ z.property.1 _ (hball z.property.2))
  have hbound t (ht : t∈S) x (hx : x∈ball x₀ (2*r)) y (hy : y∈ball x₀ (2*r)) :=
    actual_exterior_hessian_holder (hjets t ht) (hball hx) (hball hy)
      (hfar t ht x hx) (hfar t ht y hy)
  constructor
  · apply spatial_derivative_operator_joint_continuousAt (fun t => fderiv ℝ (u t))
      (fun t => fderiv ℝ (fderiv ℝ (u t))) hS hr hA hα (hcontinuous u GU hGU heU)
    · intro t ht x hx
      exact ((((hjets t ht).hinterior x (hball hx) (hfar t ht x hx)).1.fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    · intro t ht x hx y hy
      exact (le_add_of_nonneg_right (norm_nonneg
        (fderiv ℝ (fderiv ℝ (v t)) x - fderiv ℝ (fderiv ℝ (v t)) y))).trans
        (hbound t ht x hx y hy)
  · apply spatial_derivative_operator_joint_continuousAt (fun t => fderiv ℝ (v t))
      (fun t => fderiv ℝ (fderiv ℝ (v t))) hS hr hA hα (hcontinuous v GV hGV heV)
    · intro t ht x hx
      exact ((((hjets t ht).hinterior x (hball hx) (hfar t ht x hx)).2.fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    · intro t ht x hx y hy
      exact (le_add_of_nonneg_left (norm_nonneg
        (fderiv ℝ (fderiv ℝ (u t)) x - fderiv ℝ (fderiv ℝ (u t)) y))).trans
        (hbound t ht x hx y hy)

end RadialPower.ReducedC1
