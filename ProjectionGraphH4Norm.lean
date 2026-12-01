import ProjectionGraphTangentialH4Norm
import ProjectionGraphH4
import ProjectionNormalW22Estimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine quantitative H4: a compact finite-C4 graph fixes the constant
before every actual H01 solution, genuine W22 source, and derivative witness. -/
theorem compact_graph_poisson_H4_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
        (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane)
        (wgd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wg.weakGrad x i) UpperHalfPlane),
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      ∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane)
        (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) UpperHalfPlane)
        (wjkd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wjk.weakGrad x i) UpperHalfPlane),
        w22Size wjk wjkd ≤ C * (w12Size w+w22Size wg wgd) := by
  have hχ3 : ContDiff ℝ 3 χ := hχ.of_le (by norm_num)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have ha3 : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
  obtain ⟨B,hB,hBb⟩ := compact_graph_poisson_H3_w22_estimate hχ3 hc
  obtain ⟨T,hT,hTb⟩ := compact_graph_tangential_H4_estimate hχ hc
  obtain ⟨N,hN,hNb⟩ := graph_normal_formula_uniform_w22Size_le ha3 hc.deriv
  let C : ℝ := T+N*(1+B+2*T)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro u g hu w wg wgd heq j wj k wjk wjkd
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let S := w12Size w+w22Size wg wgd
  have hSn : 0 ≤ S := add_nonneg (w12Size_nonneg w) (w22Size_nonneg wg wgd)
  have hTC : T ≤ C := le_add_of_nonneg_right (by positivity)
  have hNC : N*(1+B+2*T) ≤ C := by dsimp [C]; linarith
  fin_cases j
  · exact (hTb hu w wg wgd heq wj k wjk wjkd).trans (mul_le_mul_of_nonneg_right hTC hSn)
  · have hg2 : MemW2 g UpperHalfPlane := ⟨wg,fun i => (wgd i).memW1p⟩
    have h4 := compact_graph_poisson_H4 hχ hc hu w hg2 heq
    let wt := (h4.1 0).memW1p.someWitness
    have hXX2 := h4.2 0 wt 0
    have hXY2 := h4.2 0 wt 1
    let wXX := hXX2.memW1p.someWitness
    let wXY := hXY2.memW1p.someWitness
    let wXXd (i : Fin 2) := (hXX2.gradient_memW12 hΩ wXX i).someWitness
    let wXYd (i : Fin 2) := (hXY2.gradient_memW12 hΩ wXY i).someWitness
    let wVd (i : Fin 2) := ((h4.1 1).gradient_memW12 hΩ wj i).someWitness
    have hXX : w22Size wXX wXXd ≤ T*S := hTb hu w wg wgd heq wt 0 wXX wXXd
    have hXY : w22Size wXY wXYd ≤ T*S := hTb hu w wg wgd heq wt 1 wXY wXYd
    have hV : w22Size wj wVd ≤ B*S :=
      (hBb hu w wg heq 1 wj wVd).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (w22Size_first_le wg wgd)) hB.le)
    have hid := graph_normal_derivatives_ae hΩ hχ2 hc w wt wj wg.memLp heq
    fin_cases k
    · rw [w22Size_congr_ae hΩ wjk wjkd wXY wXYd hid.1]
      exact hXY.trans (mul_le_mul_of_nonneg_right hTC hSn)
    · have hYY2 := graph_normal_formula_memW2 hΩ ha3 hc.deriv hg2 hXX2 (h4.1 1) hXY2
      let wYY := hYY2.memW1p.someWitness
      let wYYd (i : Fin 2) := (hYY2.gradient_memW12 hΩ wYY i).someWitness
      have hYY := hNb UpperHalfPlane hΩ g (fun x => wt.weakGrad x 0)
        (fun x => w.weakGrad x 1) (fun x => wt.weakGrad x 1)
        wg wXX wj wXY wgd wXXd wVd wXYd wYY wYYd
      have hgS : w22Size wg wgd ≤ S := le_add_of_nonneg_left (w12Size_nonneg w)
      rw [w22Size_congr_ae hΩ wjk wjkd wYY wYYd hid.2]
      calc
        _ ≤ N*(w22Size wg wgd+w22Size wXX wXXd+w22Size wj wVd+w22Size wXY wXYd) := hYY
        _ ≤ N*(S+T*S+B*S+T*S) := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add hgS hXX) hV) hXY) hN.le
        _ = (N*(1+B+2*T))*S := by ring
        _ ≤ C*S := mul_le_mul_of_nonneg_right hNC hSn

end RadialPower.ProjectionBoundaryRegularity
