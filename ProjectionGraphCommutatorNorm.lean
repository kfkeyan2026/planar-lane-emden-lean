import ProjectionSobolevNorm
import ProjectionGraphDifferentiatedForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A common W12 commutator constant is determined by compact finite-C3 graph
data before the domain, vector field, and every genuine Sobolev witness. -/
theorem graph_tangential_commutator_w12_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (G : E → E)
      (wG : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => G x j) Ω)
      (j : Fin 2)
      (wF : DeGiorgi.MemW1pWitness 2 (fun x =>
        (-((fderiv ℝ (graphCoefficientField χ) x) (EuclideanSpace.single 0 1)) (G x)) j) Ω),
      w12Size wF ≤ C * (w12Size (wG 0)+w12Size (wG 1)) := by
  have ha : ContDiff ℝ 2 (deriv χ) := hχ.deriv'
  have hb : ContDiff ℝ 1 (deriv (deriv χ)) := ha.deriv'
  have ha1 : ContDiff ℝ 1 (deriv χ) := ha.of_le (by norm_num)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  obtain ⟨A,hA,hAb⟩ := coordinateCompactC1MultiplyWitness_uniform_w12Size_le ha1 hc.deriv 0
  obtain ⟨B,hB,hBb⟩ := coordinateCompactC1MultiplyWitness_uniform_w12Size_le hb hc.deriv.deriv 0
  refine ⟨B+2*A*B,by positivity,?_⟩
  intro Ω hΩ G wG j wF
  let wbV := coordinateCompactC1MultiplyWitness hΩ (wG 1) hb hc.deriv.deriv 0
  let wbU := coordinateCompactC1MultiplyWitness hΩ (wG 0) hb hc.deriv.deriv 0
  let wabV := coordinateCompactC1MultiplyWitness hΩ wbV ha1 hc.deriv 0
  have hbV : w12Size wbV ≤ B*w12Size (wG 1) := hBb Ω hΩ _ (wG 1)
  have hbU : w12Size wbU ≤ B*w12Size (wG 0) := hBb Ω hΩ _ (wG 0)
  have habV : w12Size wabV ≤ A*w12Size wbV := hAb Ω hΩ _ wbV
  have hn0 := w12Size_nonneg (wG 0)
  have hn1 := w12Size_nonneg (wG 1)
  fin_cases j
  · have he : w12Size wF = w12Size wbV := w12Size_congr_ae hΩ wF wbV (by
      filter_upwards [] with x
      rw [graphCoefficientField_negative_partial_coordinates hχ2]
      rfl)
    rw [he]
    nlinarith [mul_nonneg hA.le hB.le,mul_nonneg hA.le hn0,mul_nonneg hA.le hn1]
  · have he : w12Size wF = w12Size (wbU.add (wabV.smul (-2))) :=
      w12Size_congr_ae hΩ wF (wbU.add (wabV.smul (-2))) (by
        filter_upwards [] with x
        rw [graphCoefficientField_negative_partial_coordinates hχ2]
        change deriv (deriv χ) (x 0)*G x 0-2*deriv χ (x 0)*deriv (deriv χ) (x 0)*G x 1 =
          deriv (deriv χ) (x 0)*G x 0+(-2)*(deriv χ (x 0)*(deriv (deriv χ) (x 0)*G x 1))
        ring)
    rw [he]
    have hs := w12Size_add_le wbU (wabV.smul (-2))
    have hm := w12Size_smul_le wabV (-2)
    norm_num at hm
    have hab := habV.trans (mul_le_mul_of_nonneg_left hbV hA.le)
    calc
      _ ≤ B*w12Size (wG 0)+2*(A*(B*w12Size (wG 1))) := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg hA.le (mul_nonneg hB.le hn0),mul_nonneg hB.le hn1]

end RadialPower.ProjectionBoundaryRegularity
