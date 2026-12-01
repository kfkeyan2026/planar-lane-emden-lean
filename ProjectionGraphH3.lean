import ProjectionGraphTangentialH01
import ProjectionGraphCoefficientDerivativeBounds
import ProjectionGraphNormalHigher
import ProjectionDifferentiatedWeakPDE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual H3 regularity on the half-plane from compact finite-C3 graph
coefficients and a genuine W12 scalar source. Both second derivatives and the
W12 membership of every actual second-derivative witness are conclusions. -/
theorem compact_graph_poisson_H3 {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ)
    {u g : E → ℝ} (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane)
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in UpperHalfPlane, g x*φ x) :
    (∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x j) UpperHalfPlane) ∧
    ∀ j : Fin 2, ∀ wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane,
      ∀ k : Fin 2, DeGiorgi.MemW1p 2 (fun x => wj.weakGrad x k) UpperHalfPlane := by
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have h2 := compact_graph_poisson_H2 hχ2 hc hu w wg.memLp heq
  let wt := (h2 0).someWitness
  have hut := compact_graph_poisson_tangential_memH01 hχ2 hc hu w wg.memLp heq
  have hF := graph_tangential_commutator_memW12 hΩ hχ hc h2
  let wF (j : Fin 2) := (hF j).someWitness
  have hA : ContDiff ℝ 1 (graphCoefficientField χ) := graphCoefficientField_contDiff hχ2
  obtain ⟨M,_,_,_,_,hM,_,_⟩ := compact_C2_graph_coefficient_bounds hχ2 hc
  obtain ⟨D,_,hD⟩ := compact_C2_graph_partial_bound hχ2 hc
  have heqt := differentiated_variational_equation hΩ hA hM hD w wt wg wF heq
  have hwt := compact_graph_forcing_H2 hχ2 hc hut wt wF (wg.weakGrad_component_memLp 0) heqt
  refine ⟨h2,?_⟩
  intro j wj k
  fin_cases j
  · exact memW12_congr_ae (hwt k) ((wt.isWeakGrad k).ae_eq hΩ (wj.isWeakGrad k)
      ((wt.weakGrad_component_memLp k).locallyIntegrable (by norm_num))
      ((wj.weakGrad_component_memLp k).locallyIntegrable (by norm_num)))
  · exact graph_normal_gradient_memW12 hΩ hχ hc w wt wj hwt wg.memW1p heq k

end RadialPower.ProjectionBoundaryRegularity
