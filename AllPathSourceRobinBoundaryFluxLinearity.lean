import AllPathSourceRobinLocalizedGauss

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace PlanarPDE.AllPathSourceRobin.BoundaryGaussChart
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V} (A : BoundaryGaussChart Ω)

def boundaryFluxIntegrand (F : V → V) (s : ℝ) : ℝ :=
  deriv A.graph s*(A.rotation.symm (F (A.chart (s,0)))) 0-
    (A.rotation.symm (F (A.chart (s,0)))) 1

theorem boundaryFlux_eq_integral (F : V → V) :
    A.boundaryFlux F = ∫ s in A.left..A.right,A.boundaryFluxIntegrand F s := by
  unfold boundaryFlux boundaryFluxIntegrand graphBoundaryFlux rigidVectorPullback
  apply intervalIntegral.integral_congr
  intro s _hs
  simp only [chart,rigidGraphChart_apply,zero_add]
  rfl

theorem boundaryFluxIntegrand_continuousOn {F : V → V}
    (hF : ContinuousOn F (frontier Ω)) :
    ContinuousOn (A.boundaryFluxIntegrand F) (Icc A.left A.right) := by
  have hbase : Continuous (fun s : ℝ => A.chart (s,0)) :=
    A.chart.continuous.comp (continuous_id.prodMk continuous_const)
  have hpull : ContinuousOn (fun s : ℝ => A.rotation.symm (F (A.chart (s,0))))
      (Icc A.left A.right) :=
    A.rotation.symm.continuous.comp_continuousOn
      (hF.comp hbase.continuousOn (fun _ hs => A.bottom_mem_frontier hs))
  exact ((A.smooth.continuous_deriv (by norm_num)).continuousOn.mul
    ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.comp_continuousOn hpull)).sub
    ((EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous.comp_continuousOn hpull)

theorem boundaryFlux_sub {F G : V → V}
    (hF : ContinuousOn F (frontier Ω)) (hG : ContinuousOn G (frontier Ω)) :
    A.boundaryFlux (fun x => F x-G x) = A.boundaryFlux F-A.boundaryFlux G := by
  rw [A.boundaryFlux_eq_integral,A.boundaryFlux_eq_integral,A.boundaryFlux_eq_integral]
  have he : A.boundaryFluxIntegrand (fun x => F x-G x) =
      fun s => A.boundaryFluxIntegrand F s-A.boundaryFluxIntegrand G s := by
    funext s
    simp only [boundaryFluxIntegrand,map_sub,PiLp.sub_apply]
    ring
  rw [he]
  exact intervalIntegral.integral_sub
    ((A.boundaryFluxIntegrand_continuousOn hF).intervalIntegrable_of_Icc A.left_lt_right.le)
    ((A.boundaryFluxIntegrand_continuousOn hG).intervalIntegrable_of_Icc A.left_lt_right.le)

theorem boundaryFlux_congr {F G : V → V} (he : EqOn F G (frontier Ω)) :
    A.boundaryFlux F=A.boundaryFlux G := by
  rw [A.boundaryFlux_eq_integral,A.boundaryFlux_eq_integral]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s∈Icc A.left A.right := by simpa only [uIcc_of_le A.left_lt_right.le] using hs
  dsimp only [boundaryFluxIntegrand]
  rw [he (A.bottom_mem_frontier hs')]

theorem boundaryFlux_smul (c : ℝ) (F : V → V) :
    A.boundaryFlux (fun x => c • F x)=c*A.boundaryFlux F := by
  rw [A.boundaryFlux_eq_integral,A.boundaryFlux_eq_integral]
  have he : A.boundaryFluxIntegrand (fun x => c • F x) =
      fun s => c*A.boundaryFluxIntegrand F s := by
    funext s
    simp only [boundaryFluxIntegrand,map_smul,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [he,intervalIntegral.integral_const_mul]

end PlanarPDE.AllPathSourceRobin.BoundaryGaussChart
