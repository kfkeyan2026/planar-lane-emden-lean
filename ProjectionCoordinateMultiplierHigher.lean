import ProjectionGraphNormalHigher

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem coordinateCompactC1MultiplyWitness_gradient {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
    (i j : Fin 2) (x : E) :
    (coordinateCompactC1MultiplyWitness hΩ w ha hc j).weakGrad x i =
      a (x j)*w.weakGrad x i+(if i=j then deriv a (x j) else 0)*u x := by
  change a (x j)*w.weakGrad x i+
    (fderiv ℝ (fun y : E => a (y j)) x) (EuclideanSpace.single i 1)*u x = _
  rw [fderiv_coordinate_C1 ha]

/-- Finite C2 compact one-dimensional coefficients preserve the actual W12
regularity of every weak-gradient component, so they preserve a true second
Sobolev order. No ambient compactness or smooth jets are assumed. -/
theorem coordinateCompactC2MultiplyWitness_gradient_memW12 {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hc : HasCompactSupport a) (j : Fin 2) :
    ∀ i : Fin 2, DeGiorgi.MemW1p 2
      (fun x => (coordinateCompactC1MultiplyWitness hΩ w (ha.of_le (by norm_num)) hc j).weakGrad x i) Ω := by
  intro i
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv a) := ha.deriv'
  let wfirst := coordinateCompactC1MultiplyWitness hΩ (hw i).someWitness ha1 hc j
  let wsecond := coordinateCompactC1MultiplyWitness hΩ w hd1 hc.deriv j
  simp_rw [coordinateCompactC1MultiplyWitness_gradient]
  by_cases hij : i=j
  · simpa only [if_pos hij] using (wfirst.add wsecond).memW1p
  · simpa only [if_neg hij,zero_mul,add_zero] using wfirst.memW1p

end RadialPower.ProjectionBoundaryRegularity
