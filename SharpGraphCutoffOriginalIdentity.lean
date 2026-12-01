import SharpActualGraphLowerSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace RadialPower.SharpSchauder

open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity
  ProjectionBoundaryGeometry ProjectionBoundaryRegularity.ClassicalBridge SignedGreen
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem localized_graph_odd_original_eqOn {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {R t : ℝ} (ht : 0 < t) (htR : t ≤ R)
    (hdom : ∀ x ∈ ball (0 : E) R,
      x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP)
    {η P : E → ℝ} (hη : EqOn η (fun _ => 1) (ball (0 : E) t))
    (hz : EqOn P (fun _ => 0) (frontier Ω)) :
    EqOn (oddExtension (fun x => η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
      (P ∘ euclideanGraphLift χ) x)) (P ∘ euclideanGraphLift χ)
      (ball (0 : E) t ∩ {x : E | 0 ≤ x 1}) := by
  intro x hx
  have hxR : x ∈ ball (0 : E) R := ball_subset_ball htR hx.1
  by_cases hpos : 0 < x 1
  · have hxHP : x ∈ HP := by
      change 0 < x 1
      exact hpos
    have hxΩ : x ∈ euclideanGraphLift χ ⁻¹' Ω := (hdom x hxR).2 hxHP
    simp [oddExtension, hpos, hη hx.1, Set.indicator_of_mem hxΩ]
  · have hxzero : x 1 = 0 := le_antisymm (le_of_not_gt hpos) hx.2
    have hcont : Continuous (euclideanGraphLift χ) :=
      (euclideanGraphLift_contDiff hχ).continuous
    have hmaps :
        ball (0 : E) t ∩ {y : E | 0 < y 1} ⊆
          euclideanGraphLift χ ⁻¹' closure Ω := by
      intro y hy
      have hyR : y ∈ ball (0 : E) R := ball_subset_ball htR hy.1
      have hyHP : y ∈ HP := by
        change 0 < y 1
        exact hy.2
      exact subset_closure ((hdom y hyR).2 hyHP)
    have hclosure :
        closure (ball (0 : E) t ∩ {y : E | 0 < y 1}) ⊆
          euclideanGraphLift χ ⁻¹' closure Ω :=
      closure_minimal hmaps (isClosed_closure.preimage hcont)
    have hxclosure : euclideanGraphLift χ x ∈ closure Ω := by
      apply hclosure
      rw [(halfBall_geometry (c := (0 : E)) (by simp) ht).2.2.1]
      exact ⟨ball_subset_closedBall hx.1, hx.2⟩
    have hxnot : euclideanGraphLift χ x ∉ Ω := by
      intro hxΩ
      have hxHP := (hdom x hxR).1 hxΩ
      change 0 < x 1 at hxHP
      simp [hxzero] at hxHP
    have hxfrontier : euclideanGraphLift χ x ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hxclosure, hxnot⟩
    have hP : P (euclideanGraphLift χ x) = 0 := hz hxfrontier
    simp [oddExtension, hxzero, Function.comp_apply, hP]

theorem localized_graph_odd_original_complex_eqOn {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {R t : ℝ} (ht : 0 < t) (htR : t ≤ R)
    (hdom : ∀ x ∈ ball (0 : E) R,
      x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP)
    {η P : E → ℝ} (hη : EqOn η (fun _ => 1) (ball (0 : E) t))
    (hz : EqOn P (fun _ => 0) (frontier Ω)) :
    EqOn ((oddExtension (fun x => η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
      (P ∘ euclideanGraphLift χ) x)) ∘ planeComplex.symm)
      ((P ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
      (ball (0 : ℂ) t ∩ {z : ℂ | 0 ≤ z.im}) := by
  intro z hzmem
  have him : (planeComplex.symm z) 1 = z.im := by
    change (Complex.orthonormalBasisOneI.repr z) 1 = z.im
    simp [Complex.orthonormalBasisOneI_repr_apply]
  have hball : planeComplex.symm z ∈ ball (0 : E) t := by
    have hzball := hzmem.1
    rw [mem_ball, dist_zero_right] at hzball ⊢
    simpa only [planeComplex.symm.norm_map] using hzball
  exact localized_graph_odd_original_eqOn hΩ hχ ht htR hdom hη hz
    ⟨hball, by
      change 0 ≤ (planeComplex.symm z) 1
      rw [him]
      exact hzmem.2⟩

end RadialPower.SharpSchauder
