import NormalizedBoundaryActualComparison
import NormalizedBoundaryLinearArea

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

/-- Actual C2 geometry and the actual cooperative PDE comparison supply the
same density and linear layer-mass constants for every solution, both
components, and every positive real power. -/
theorem actual_normalized_power_boundary_bounds (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ δ γ C : ℝ, 0 < δ ∧ 0 < γ ∧ 0 < C ∧ 2*δ ≤ 1 ∧
      ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ S : Solution D p q,
      ∀ w : Plane → ℝ, (w = S.u ∨ w = S.v) → ∀ b : ℝ, 0 < b →
        IntegrableOn (fun x => (w x)^b) D.region ∧
        0 < (∫ x in D.region, (w x)^b) ∧
        (∀ x ∈ interiorBoundaryLayer D.region (2*δ),
          (w x)^b / (∫ y in D.region, (w y)^b) ≤ γ⁻¹) ∧
        ∀ t : ℝ, 0 < t → t < 2*δ →
          (∫ x in interiorBoundaryLayer D.region t, (w x)^b) /
            (∫ x in D.region, (w x)^b) ≤ C*t := by
  obtain ⟨δ,γ,hδ,hγ,hδ1,hcomparison⟩ := actual_uniform_boundary_pair_comparison D hg
  obtain ⟨A,hA,harea⟩ := domain_boundary_layer_linear_area D hg
  refine ⟨δ,γ,A/γ,hδ,hγ,div_pos hA hγ,hδ1,?_⟩
  intro p q hp hq S w hw b hb
  have hwc : ContinuousOn w (closure D.region) := by
    rcases hw with rfl | rfl
    · exact S.continuous_u
    · exact S.continuous_v
  have hwp : ∀ x ∈ D.region, 0 < w x := by
    rcases hw with rfl | rfl
    · exact S.positive_u
    · exact S.positive_v
  have hc : ∀ x ∈ interiorBoundaryLayer D.region (2*δ),
      ComparisonSetAt D.region w γ x := by
    intro x hx
    have h := (hcomparison p q hp hq S x hx).components
    rcases hw with rfl | rfl
    · exact h.1
    · exact h.2
  refine ⟨domain_positive_power_integrable D hwc hb,
    domain_positive_power_integral_pos D hwc hwp hb,
    fun x hx => comparison_set_normalized_power_bound D hwc hwp hb hγ hx.1 (hc x hx),?_⟩
  intro t ht htδ
  have hct : ∀ x ∈ interiorBoundaryLayer D.region t,
      ComparisonSetAt D.region w γ x :=
    fun x hx => hc x (interiorBoundaryLayer_mono D.region htδ.le hx)
  calc
    (∫ x in interiorBoundaryLayer D.region t, (w x)^b) /
        (∫ x in D.region, (w x)^b) ≤
        volume.real (interiorBoundaryLayer D.region t) / γ :=
      normalized_power_layer_mass_le_area D hwc hwp hb hγ hct
    _ ≤ (A*t)/γ := div_le_div_of_nonneg_right (harea ht (htδ.le.trans hδ1)).2 hγ.le
    _ = (A/γ)*t := by ring

end PlanarPDE.NormalizedBoundary
