import ProjectionSobolevSecondOrder
import ProjectionGraphDifferentiatedForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal true tangential coefficient commutator preserves two
Sobolev orders for actual compact finite-C4 graph data. -/
theorem graph_tangential_commutator_memW2 {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ)
    {G : E → E} (hG : ∀ j : Fin 2, MemW2 (fun x => G x j) Ω) :
    ∀ j : Fin 2, MemW2
      (fun x => (-((fderiv ℝ (graphCoefficientField χ) x)
        (EuclideanSpace.single 0 1)) (G x)) j) Ω := by
  have ha3 : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
  have ha2 : ContDiff ℝ 2 (deriv χ) := ha3.of_le (by norm_num)
  have hb2 : ContDiff ℝ 2 (deriv (deriv χ)) := ha3.deriv'
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hbV := (hG 1).coordinateCompactC2_mul hΩ hb2 hc.deriv.deriv 0
  have hbU := (hG 0).coordinateCompactC2_mul hΩ hb2 hc.deriv.deriv 0
  have habV := hbV.coordinateCompactC2_mul hΩ ha2 hc.deriv 0
  intro j
  simp_rw [graphCoefficientField_negative_partial_coordinates hχ2]
  fin_cases j
  · exact hbV
  · convert! hbU.sub (habV.smul 2) using 1
    funext x
    change deriv (deriv χ) (x 0)*G x 0-2*deriv χ (x 0)*deriv (deriv χ) (x 0)*G x 1 =
      deriv (deriv χ) (x 0)*G x 0-2*(deriv χ (x 0)*(deriv (deriv χ) (x 0)*G x 1))
    ring

theorem graph_normal_formula_memW2 {Ω : Set E} (hΩ : IsOpen Ω)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hc : HasCompactSupport a)
    {g XX V XY : E → ℝ} (hg : MemW2 g Ω) (hXX : MemW2 XX Ω)
    (hV : MemW2 V Ω) (hXY : MemW2 XY Ω) :
    MemW2 (fun x => (-g x-XX x+deriv a (x 0)*V x+2*a (x 0)*XY x)/(1+a (x 0)^2)) Ω := by
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by norm_num)
  have hd2 : ContDiff ℝ 2 (deriv a) := ha.deriv'
  have hdV := hV.coordinateCompactC2_mul hΩ hd2 hc.deriv 0
  have haXY := hXY.coordinateCompactC2_mul hΩ ha2 hc 0
  have hN := ((hg.neg.sub hXX).add hdV).add (haXY.smul 2)
  convert! hN.div_one_add_square hΩ ha2 hc 0 using 1
  funext x
  ring

end RadialPower.ProjectionBoundaryRegularity
