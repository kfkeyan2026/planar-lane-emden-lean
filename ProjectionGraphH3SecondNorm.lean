import ProjectionGraphH3Norm
import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- H3 bounds the full genuine W22 size of each first partial, with a graph-only constant. -/
theorem compact_graph_poisson_H3_w22_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
        (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane),
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      ∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane)
        (wjd : ∀ k : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) UpperHalfPlane),
        w22Size wj wjd ≤ C * (w12Size w+w12Size wg) := by
  obtain ⟨B,hB,hBb⟩ := compact_graph_poisson_H2_w12_estimate (hχ.of_le (by norm_num)) hc
  obtain ⟨T,hT,hTb⟩ := compact_graph_poisson_H3_estimate hχ hc
  refine ⟨B+2*T,by positivity,?_⟩
  intro u g hu w wg heq j wj wjd
  have hv := (hBb hu w wg.memLp heq j wj).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (w12Size_value_le wg)) hB.le)
  have h0 := hTb hu w wg heq j wj 0 (wjd 0)
  have h1 := hTb hu w wg heq j wj 1 (wjd 1)
  unfold w22Size
  simp only [Fin.sum_univ_two]
  nlinarith only [hv,h0,h1]

end RadialPower.ProjectionBoundaryRegularity
