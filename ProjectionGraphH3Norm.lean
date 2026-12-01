import ProjectionGraphTangentialH3Norm
import ProjectionGraphNormalIdentification
import ProjectionNormalW12Estimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine quantitative H3: the compact C3 graph chooses the constant
before the actual solution, source, and every real derivative witness. -/
theorem compact_graph_poisson_H3_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
        (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane),
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      ∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane)
        (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) UpperHalfPlane),
        w12Size wjk ≤ C * (w12Size w+w12Size wg) := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have ha2 : ContDiff ℝ 2 (deriv χ) := hχ.deriv'
  obtain ⟨B,hB,hBb⟩ := compact_graph_poisson_H2_w12_estimate hχ2 hc
  obtain ⟨T,hT,hTb⟩ := compact_graph_tangential_H3_estimate hχ hc
  obtain ⟨N,hN,hNb⟩ := graph_normal_formula_uniform_w12Size_le ha2 hc.deriv
  let C : ℝ := T+N*(1+B+2*T)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u g hu w wg heq j wj k wjk
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let S := w12Size w+w12Size wg
  have hSn : 0 ≤ S := add_nonneg (w12Size_nonneg w) (w12Size_nonneg wg)
  have hTC : T ≤ C := le_add_of_nonneg_right (by positivity)
  have hNC : N*(1+B+2*T) ≤ C := by dsimp [C]; linarith
  fin_cases j
  · exact (hTb hu w wg heq wj k wjk).trans (mul_le_mul_of_nonneg_right hTC hSn)
  · have h3 := compact_graph_poisson_H3 hχ hc hu w wg heq
    let wt := (h3.1 0).someWitness
    let wXX := (h3.2 0 wt 0).someWitness
    let wXY := (h3.2 0 wt 1).someWitness
    have hXX : w12Size wXX ≤ T*S := hTb hu w wg heq wt 0 wXX
    have hXY : w12Size wXY ≤ T*S := hTb hu w wg heq wt 1 wXY
    have hV : w12Size wj ≤ B*S :=
      (hBb hu w wg.memLp heq 1 wj).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (w12Size_value_le wg)) hB.le)
    have hid := graph_normal_derivatives_ae hΩ hχ2 hc w wt wj wg.memLp heq
    fin_cases k
    · rw [w12Size_congr_ae hΩ wjk wXY hid.1]
      exact hXY.trans (mul_le_mul_of_nonneg_right hTC hSn)
    · let wYY := (graph_normal_formula_memW12 hΩ ha2 hc.deriv wg.memW1p
        wXX.memW1p wj.memW1p wXY.memW1p).someWitness
      have hYY := hNb UpperHalfPlane hΩ g (fun x => wt.weakGrad x 0)
        (fun x => w.weakGrad x 1) (fun x => wt.weakGrad x 1) wg wXX wj wXY wYY
      have hgS : w12Size wg ≤ S := le_add_of_nonneg_left (w12Size_nonneg w)
      rw [w12Size_congr_ae hΩ wjk wYY hid.2]
      calc
        _ ≤ N*(w12Size wg+w12Size wXX+w12Size wj+w12Size wXY) := hYY
        _ ≤ N*(S+T*S+B*S+T*S) := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add hgS hXX) hV) hXY) hN.le
        _ = (N*(1+B+2*T))*S := by ring
        _ ≤ C*S := mul_le_mul_of_nonneg_right hNC hSn

end RadialPower.ProjectionBoundaryRegularity
