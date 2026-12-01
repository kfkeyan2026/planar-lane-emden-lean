import ProjectionGraphH4Norm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A single H3 interface gives actual derivative existence and the genuine
common bound, from the scalar weak PDE alone and actual W12 source data. -/
theorem compact_graph_poisson_H3_quantitative {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
        (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane),
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      (∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x j) UpperHalfPlane) ∧
      (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane)
        (k : Fin 2), DeGiorgi.MemW1p 2 (fun x => wj.weakGrad x k) UpperHalfPlane) ∧
      (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane)
        (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) UpperHalfPlane),
        w12Size wjk ≤ C * (w12Size w+w12Size wg)) := by
  obtain ⟨C,hC,hb⟩ := compact_graph_poisson_H3_estimate hχ hc
  refine ⟨C,hC,?_⟩
  intro u g hu w wg heq
  have h := compact_graph_poisson_H3 hχ hc hu w wg heq
  exact ⟨h.1,h.2,hb hu w wg heq⟩

/-- A single H4 interface gives actual derivatives through order four and
their common norm bound. Only the graph, true H01 solution, true W22 source,
and actual scalar variational PDE are inputs; no target regularity is assumed. -/
theorem compact_graph_poisson_H4_quantitative {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
        (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane)
        (wgd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wg.weakGrad x i) UpperHalfPlane),
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      (∀ j : Fin 2, MemW2 (fun x => w.weakGrad x j) UpperHalfPlane) ∧
      (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane)
        (k : Fin 2), MemW2 (fun x => wj.weakGrad x k) UpperHalfPlane) ∧
      (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane)
        (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) UpperHalfPlane)
        (wjkd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wjk.weakGrad x i) UpperHalfPlane),
        w22Size wjk wjkd ≤ C * (w12Size w+w22Size wg wgd)) := by
  obtain ⟨C,hC,hb⟩ := compact_graph_poisson_H4_estimate hχ hc
  refine ⟨C,hC,?_⟩
  intro u g hu w wg wgd heq
  have h := compact_graph_poisson_H4 hχ hc hu w ⟨wg,fun i => (wgd i).memW1p⟩ heq
  exact ⟨h.1,h.2,hb hu w wg wgd heq⟩

end RadialPower.ProjectionBoundaryRegularity
