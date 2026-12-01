import SharpOddDiskLinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen ProjectionWeak DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The genuine C1 estimate of the chosen disk solution transports through
the plane isometry, with the same constant and without a Hessian estimate. -/
theorem oddDisk_lower_jets_bound {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hrR : r<R) (f : FlatHolderData α S)
    (x : ℂ) (hx : x∈flatHalfDisk r) :
    |oddDiskComplexPotential hα hα1 hR f x|+
      ‖fderivWithin ℝ (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x‖≤
        oddDiskDirichletConstant hα hα1 S R hR*‖f‖ := by
  let P := oddDiskDirichletPotential hα hα1 hR f
  let e := planeComplex.symm
  have hxR : e x∈ball (0:E₂) R := by
    simpa only [mem_ball,dist_zero_right,e.norm_map] using hx.1.trans_lt hrR
  have hnb : closedBall (0:E₂) R∈𝓝 (e x) :=
    mem_of_superset (isOpen_ball.mem_nhds hxR) ball_subset_closedBall
  have hspec := oddDiskDirichletPotential_spec hα hα1 hR f
  have hPc : ContDiffAt ℝ 1 P (e x) := hspec.1.contDiffAt hnb
  have hPd : DifferentiableAt ℝ P (e x) := hPc.differentiableAt (by norm_num)
  have hUd : DifferentiableAt ℝ (P ∘ e) x := hPd.comp x e.differentiableAt
  have hd : fderiv ℝ (P ∘ e) x=
      (fderiv ℝ P (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    simpa only [e.fderiv] using fderiv_comp x hPd e.differentiableAt
  have hbd := hspec.2.2.2.2.1 (e x) (ball_subset_closedBall hxR)
  change |P (e x)|+‖fderivWithin ℝ P (closedBall (0:E₂) R) (e x)‖≤_ at hbd
  rw [fderivWithin_of_mem_nhds hnb] at hbd
  change |P (e x)|+‖fderivWithin ℝ (P ∘ e) {z : ℂ | 0≤z.im} x‖≤_
  rw [hUd.fderivWithin (complex_upper_uniqueDiff x hx.2),hd]
  have hn : ‖(fderiv ℝ P (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap‖≤
      ‖fderiv ℝ P (e x)‖ := by
    simpa only [LinearIsometryEquiv.norm_toContinuousLinearMap,mul_one] using
      ContinuousLinearMap.opNorm_comp_le (fderiv ℝ P (e x)) e.toContinuousLinearEquiv.toContinuousLinearMap
  linarith

/-- The zeroth and first actual within-jets are bounded linear operators.
The second jet remains the previously proved linear map until closed graph. -/
def oddDiskLowerJetCLM {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hrR : r<R) (j : ℕ) (hj : j≤1) :
    FlatHolderData α S →L[ℝ]
      C(flatHalfDisk r,ContinuousMultilinearMap ℝ (fun _ : Fin j=>ℂ) ℝ) := by
  let L := oddDiskJetLinear (S:=S) hα hα1 hR hrR j (by omega)
  let C := oddDiskDirichletConstant hα hα1 S R hR
  have hC : 0<C := oddDiskDirichletConstant_pos hα hα1 S R hR
  exact LinearMap.mkContinuous (𝕜:=ℝ) (E:=FlatHolderData α S)
    (F:=C(flatHalfDisk r,ContinuousMultilinearMap ℝ (fun _ : Fin j=>ℂ) ℝ)) L C (fun f=>by
    apply (ContinuousMap.norm_le (L f) (by positivity)).mpr
    intro x
    change ‖iteratedFDerivWithin ℝ j (oddDiskComplexPotential hα hα1 hR f)
      {z : ℂ | 0≤z.im} x‖≤_
    have hb := oddDisk_lower_jets_bound hα hα1 hR hrR f x x.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs]
      linarith [norm_nonneg (fderivWithin ℝ (oddDiskComplexPotential hα hα1 hR f)
        {z : ℂ | 0≤z.im} x)]
    · rw [norm_iteratedFDerivWithin_one _ (complex_upper_uniqueDiff x x.2.2)]
      linarith [abs_nonneg (oddDiskComplexPotential hα hα1 hR f x)])

@[simp] theorem oddDiskLowerJetCLM_apply {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hrR : r<R) (j : ℕ) (hj : j≤1)
    (f : FlatHolderData α S) (x : flatHalfDisk r) :
    oddDiskLowerJetCLM hα hα1 hR hrR j hj f x=
      iteratedFDerivWithin ℝ j (oddDiskComplexPotential hα hα1 hR f)
        {z : ℂ | 0≤z.im} x := rfl

def oddDiskFirstJetCLM {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hrR : r<R) :
    FlatHolderData α S →L[ℝ]
      C(flatHalfDisk r,ContinuousMultilinearMap ℝ (fun _ : Fin 1=>ℂ) ℝ) :=
  oddDiskLowerJetCLM hα hα1 hR hrR 1 le_rfl

@[simp] theorem oddDiskFirstJetCLM_apply {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hrR : r<R)
    (f : FlatHolderData α S) (x : flatHalfDisk r) :
    oddDiskFirstJetCLM hα hα1 hR hrR f x=
      iteratedFDerivWithin ℝ 1 (oddDiskComplexPotential hα hα1 hR f)
        {z : ℂ | 0≤z.im} x := rfl

end RadialPower.SharpSchauder
