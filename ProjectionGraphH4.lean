import ProjectionGraphH3
import ProjectionGraphNormalFourth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual H4 regularity on the half-plane from compact finite-C4 graph
coefficients, a genuine H01 weak solution and a genuine W22 source. The
second Sobolev order of every actual Hessian component is a conclusion. -/
theorem compact_graph_poisson_H4 {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ)
    {u g : E → ℝ} (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    (hg : MemW2 g UpperHalfPlane)
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in UpperHalfPlane, g x*φ x) :
    (∀ j : Fin 2, MemW2 (fun x => w.weakGrad x j) UpperHalfPlane) ∧
    ∀ j : Fin 2, ∀ wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane,
      ∀ k : Fin 2, MemW2 (fun x => wj.weakGrad x k) UpperHalfPlane := by
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hχ3 : ContDiff ℝ 3 χ := hχ.of_le (by norm_num)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  let wg := hg.memW1p.someWitness
  have h3 := compact_graph_poisson_H3 hχ3 hc hu w wg heq
  have hG2 (j : Fin 2) : MemW2 (fun x => w.weakGrad x j) UpperHalfPlane :=
    ⟨(h3.1 j).someWitness,h3.2 j (h3.1 j).someWitness⟩
  let wt := (h3.1 0).someWitness
  have hut := compact_graph_poisson_tangential_memH01 hχ2 hc hu w wg.memLp heq
  have hF2 := graph_tangential_commutator_memW2 hΩ hχ hc hG2
  let wF (j : Fin 2) := (hF2 j).memW1p.someWitness
  have hA : ContDiff ℝ 1 (graphCoefficientField χ) := graphCoefficientField_contDiff hχ2
  obtain ⟨M,_,_,_,_,hM,_,_⟩ := compact_C2_graph_coefficient_bounds hχ2 hc
  obtain ⟨D,_,hD⟩ := compact_C2_graph_partial_bound hχ2 hc
  have heqt := differentiated_variational_equation hΩ hA hM hD w wt wg wF heq
  have hs := sobolev_forcing_scalar_reduction hΩ wt wF (wg.weakGrad_component_memLp 0) heqt
  have hdiv : DeGiorgi.MemW1p 2
      (fun x => ∑ j : Fin 2, (wF j).weakGrad x j) UpperHalfPlane := by
    simpa only [Fin.sum_univ_two] using
      (((hF2 0).gradient_memW12 hΩ (wF 0) 0).someWitness.add
        ((hF2 1).gradient_memW12 hΩ (wF 1) 1).someWitness).memW1p
  have hsource : DeGiorgi.MemW1p 2
      (fun x => wg.weakGrad x 0-∑ j : Fin 2, (wF j).weakGrad x j) UpperHalfPlane := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      (((hg.gradient_memW12 hΩ wg 0).someWitness).add
        (hdiv.someWitness.smul (-1))).memW1p
  have ht3 := compact_graph_poisson_H3 hχ3 hc hut wt hsource.someWitness hs.2
  have hwt2 (k : Fin 2) : MemW2 (fun x => wt.weakGrad x k) UpperHalfPlane :=
    ⟨(ht3.1 k).someWitness,ht3.2 k (ht3.1 k).someWitness⟩
  refine ⟨hG2,?_⟩
  intro j wj k
  fin_cases j
  · exact MemW2.congr_ae (hwt2 k) ((wt.isWeakGrad k).ae_eq hΩ (wj.isWeakGrad k)
      ((wt.weakGrad_component_memLp k).locallyIntegrable (by norm_num))
      ((wj.weakGrad_component_memLp k).locallyIntegrable (by norm_num)))
  · exact graph_normal_gradient_memW2 hΩ hχ hc w wt wj (hG2 1) hwt2 hg heq k

end RadialPower.ProjectionBoundaryRegularity
