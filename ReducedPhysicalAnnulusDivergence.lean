import ReducedPhysicalDivergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set MeasureTheory DifferentialGeometry.Analysis
open scoped Topology ContDiff Interval

namespace RadialPower.ReducedEquations

open ProjectedLinear

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physical_annulus_divergence {F G : E → ℝ} {ξ : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hF : ∀ x, ‖x - ξ‖ ∈ Icc r R → ContDiffAt ℝ 1 F x)
    (hG : ∀ x, ‖x - ξ‖ ∈ Icc r R → ContDiffAt ℝ 1 G x) :
    (∫ x in {x : E | ‖x - ξ‖ ∈ Icc r R},
      fderiv ℝ F x (EuclideanSpace.single 0 1) +
        fderiv ℝ G x (EuclideanSpace.single 1 1)) =
      (∫ θ in -Real.pi..Real.pi, R *
        (F (physicalCircle ξ R θ) * Real.cos θ +
          G (physicalCircle ξ R θ) * Real.sin θ)) -
      ∫ θ in -Real.pi..Real.pi, r *
        (F (physicalCircle ξ r θ) * Real.cos θ +
          G (physicalCircle ξ r θ) * Real.sin θ) := by
  let H : ℂ ≃ₜ E :=
    complexPlaneIsometry.toHomeomorph.trans (Homeomorph.addLeft ξ)
  have hm : MeasurePreserving H volume volume :=
    (measurePreserving_add_left volume ξ).comp complexPlaneIsometry.measurePreserving
  have hnorm (z : ℂ) : ‖physicalComplexChart ξ z - ξ‖ = ‖z‖ := by
    simp [physicalComplexChart, complexPlaneIsometry.norm_map]
  have he :
      H ⁻¹' {x : E | ‖x - ξ‖ ∈ Icc r R} =
        {z : ℂ | ‖z‖ ∈ Icc r R} := by
    ext z
    change (‖physicalComplexChart ξ z - ξ‖ ∈ Icc r R) ↔
      (‖z‖ ∈ Icc r R)
    rw [hnorm]
  have ht := hm.setIntegral_preimage_emb H.measurableEmbedding
    (fun x : E =>
      fderiv ℝ F x (EuclideanSpace.single 0 1) +
        fderiv ℝ G x (EuclideanSpace.single 1 1))
    {x : E | ‖x - ξ‖ ∈ Icc r R}
  rw [he] at ht
  have hc : ContDiff ℝ 1 (physicalComplexChart ξ) :=
    contDiff_const.add complexPlaneIsometry.toContinuousLinearEquiv.contDiff
  have hmem (z : ℂ) (hz : ‖z‖ ∈ Icc r R) :
      ‖physicalComplexChart ξ z - ξ‖ ∈ Icc r R := by
    rw [hnorm]
    exact hz
  have hh := integral_complexDivergence_annulus hr hrR
    (fun z hz => (hF _ (hmem z hz)).comp z hc.contDiffAt)
    (fun z hz => (hG _ (hmem z hz)).comp z hc.contDiffAt)
  calc
    (∫ x in {x : E | ‖x - ξ‖ ∈ Icc r R},
      fderiv ℝ F x (EuclideanSpace.single 0 1) +
        fderiv ℝ G x (EuclideanSpace.single 1 1)) =
      ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
        fderiv ℝ F (physicalComplexChart ξ z) (EuclideanSpace.single 0 1) +
          fderiv ℝ G (physicalComplexChart ξ z) (EuclideanSpace.single 1 1) := by
      exact ht.symm
    _ = ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
        complexDivergence (fun w => F (physicalComplexChart ξ w))
          (fun w => G (physicalComplexChart ξ w)) z := by
      apply setIntegral_congr_fun
        (measurableSet_Icc.preimage continuous_norm.measurable)
      intro z hz
      dsimp only [complexDivergence]
      rw [fderiv_physicalComplexChart
          ((hF _ (hmem z hz)).differentiableAt (by norm_num)),
        fderiv_physicalComplexChart
          ((hG _ (hmem z hz)).differentiableAt (by norm_num))]
      congr 2 <;> ext i <;> fin_cases i <;> simp [complexPlaneIsometry]
    _ = _ := by
      simpa only [physicalCircle, Function.comp_def] using hh

end RadialPower.ReducedEquations
