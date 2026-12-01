import ProjectionSobolevSecondNorm
import ProjectionGraphDifferentiatedForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A common W22 bound for the actual differentiated graph coefficient,
with the constant fixed before the domain, field, and all actual witnesses. -/
theorem graph_tangential_commutator_w22_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (G : E → E)
      (wG : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => G x j) Ω)
      (wGd : ∀ j i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wG j).weakGrad x i) Ω)
      (j : Fin 2)
      (wF : DeGiorgi.MemW1pWitness 2 (fun x =>
        (-((fderiv ℝ (graphCoefficientField χ) x) (EuclideanSpace.single 0 1)) (G x)) j) Ω)
      (wFd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wF.weakGrad x i) Ω),
      w22Size wF wFd ≤ C * (w22Size (wG 0) (wGd 0)+w22Size (wG 1) (wGd 1)) := by
  have ha3 : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
  have ha : ContDiff ℝ 2 (deriv χ) := ha3.of_le (by norm_num)
  have hb : ContDiff ℝ 2 (deriv (deriv χ)) := ha3.deriv'
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  obtain ⟨A,hA,hAb⟩ := coordinateCompactC2MultiplyWitness_uniform_w22Size_le ha hc.deriv 0
  obtain ⟨B,hB,hBb⟩ := coordinateCompactC2MultiplyWitness_uniform_w22Size_le hb hc.deriv.deriv 0
  refine ⟨B+2*A*B,by positivity,?_⟩
  intro Ω hΩ G wG wGd j wF wFd
  let wbV := coordinateCompactC1MultiplyWitness hΩ (wG 1) (hb.of_le (by norm_num)) hc.deriv.deriv 0
  let wbU := coordinateCompactC1MultiplyWitness hΩ (wG 0) (hb.of_le (by norm_num)) hc.deriv.deriv 0
  let wbVd (i : Fin 2) := (coordinateCompactC2MultiplyWitness_gradient_memW12 hΩ (wG 1)
    (fun k => (wGd 1 k).memW1p) hb hc.deriv.deriv 0 i).someWitness
  let wbUd (i : Fin 2) := (coordinateCompactC2MultiplyWitness_gradient_memW12 hΩ (wG 0)
    (fun k => (wGd 0 k).memW1p) hb hc.deriv.deriv 0 i).someWitness
  let wabV := coordinateCompactC1MultiplyWitness hΩ wbV (ha.of_le (by norm_num)) hc.deriv 0
  let wabVd (i : Fin 2) := (coordinateCompactC2MultiplyWitness_gradient_memW12 hΩ wbV
    (fun k => (wbVd k).memW1p) ha hc.deriv 0 i).someWitness
  have hbV : w22Size wbV wbVd ≤ B*w22Size (wG 1) (wGd 1) := hBb Ω hΩ _ (wG 1) (wGd 1) wbVd
  have hbU : w22Size wbU wbUd ≤ B*w22Size (wG 0) (wGd 0) := hBb Ω hΩ _ (wG 0) (wGd 0) wbUd
  have habV : w22Size wabV wabVd ≤ A*w22Size wbV wbVd := hAb Ω hΩ _ wbV wbVd wabVd
  have hn0 := w22Size_nonneg (wG 0) (wGd 0)
  have hn1 := w22Size_nonneg (wG 1) (wGd 1)
  fin_cases j
  · have he : w22Size wF wFd = w22Size wbV wbVd :=
      w22Size_congr_ae hΩ wF wFd wbV wbVd (by
        filter_upwards [] with x
        rw [graphCoefficientField_negative_partial_coordinates hχ2]
        rfl)
    rw [he]
    nlinarith [mul_nonneg hA.le hB.le,mul_nonneg hA.le hn0,mul_nonneg hA.le hn1]
  · let wN := wbU.add (wabV.smul (-2))
    let wNd (i : Fin 2) := (wbUd i).add ((wabVd i).smul (-2))
    have he : w22Size wF wFd = w22Size wN wNd :=
      w22Size_congr_ae hΩ wF wFd wN wNd (by
        filter_upwards [] with x
        rw [graphCoefficientField_negative_partial_coordinates hχ2]
        change deriv (deriv χ) (x 0)*G x 0-2*deriv χ (x 0)*deriv (deriv χ) (x 0)*G x 1 =
          deriv (deriv χ) (x 0)*G x 0+(-2)*(deriv χ (x 0)*(deriv (deriv χ) (x 0)*G x 1))
        ring)
    rw [he]
    have hs := w22Size_add_le wbU wbUd (wabV.smul (-2)) (fun i => (wabVd i).smul (-2))
    have hm := w22Size_smul_le wabV wabVd (-2)
    norm_num at hm
    have hab := habV.trans (mul_le_mul_of_nonneg_left hbV hA.le)
    calc
      _ ≤ B*w22Size (wG 0) (wGd 0)+2*(A*(B*w22Size (wG 1) (wGd 1))) := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg hA.le (mul_nonneg hB.le hn0),mul_nonneg hB.le hn1]

end RadialPower.ProjectionBoundaryRegularity
