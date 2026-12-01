import PaperC2HolderInverseJet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Metric
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.BoundaryGeometry
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The inverse of the actual rigid graph chart has a Holder Hessian on
the image of the chosen closed patch, derived from the graph curvature. -/
theorem orientedGraphChart_inverse_hessian_holder
    (e : E ≃ₗᵢ[ℝ] E) (a : E) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    {α K : ℝ≥0} {r : ℝ}
    (hH : HolderOnWith K α (fun z : E => deriv (deriv χ) (z 0)) (closedBall 0 r))
    {S : Set E} (hS : S ⊆ closedBall 0 r) :
    ∃ J : ℝ≥0, HolderOnWith J α
      (iteratedFDeriv ℝ 2 (orientedGraphChart e a (hχ.of_le (by norm_num))).symm)
      ((orientedGraphChart e a (hχ.of_le (by norm_num))) '' S) := by
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  let L : E →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let p : E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp coordinatesToPlane.symm.toContinuousLinearMap).comp L
  let v : E := EuclideanSpace.single 1 1
  have hcoord (z : E) : p (T z-a)=z 0 := by
    change (e.symm ((e (euclideanGraphLift χ z)+a)-a)) 0=z 0
    simp only [add_sub_cancel_right,e.symm_apply_apply]
    rfl
  have hinv : (T.symm : E → E) = fun y => L (y-a)-χ (p (y-a)) • v := by
    funext y
    ext i
    fin_cases i <;> simp [T,orientedGraphChart,euclideanGraphHomeomorph,
      euclideanGraphFlatten,graphFlatten, L,p,v,Rigid.chart_symm_apply,
      coordinatesToPlane]
  have hpH : HolderOnWith K α (fun y => deriv (deriv χ) (p (y-a))) (T '' S) := by
    rintro x ⟨z,hz,rfl⟩ y ⟨w,hw,rfl⟩
    dsimp only
    rw [hcoord,hcoord]
    have hz' : EuclideanSpace.single (0 : Fin 2) (z 0) ∈ closedBall (0 : E) r := by
      rw [mem_closedBall,dist_zero_right,PiLp.norm_single]
      exact (PiLp.norm_apply_le z 0).trans (by simpa only [mem_closedBall,dist_zero_right] using hS hz)
    have hw' : EuclideanSpace.single (0 : Fin 2) (w 0) ∈ closedBall (0 : E) r := by
      rw [mem_closedBall,dist_zero_right,PiLp.norm_single]
      exact (PiLp.norm_apply_le w 0).trans (by simpa only [mem_closedBall,dist_zero_right] using hS hw)
    have hh := hH _ hz' _ hw'
    simp only [PiLp.single_apply,ite_true,PiLp.edist_single_same] at hh
    apply hh.trans
    gcongr
    have hd := PiLp.edist_apply_le (e.symm (T z-a)) (e.symm (T w-a)) 0
    have hcz : (e.symm (T z-a)) 0=z 0 := hcoord z
    have hcw : (e.symm (T w-a)) 0=w 0 := hcoord w
    simpa only [hcz,hcw,e.symm.isometry.edist_eq,edist_sub_right] using hd
  obtain ⟨J,hJ⟩ := affine_graph_inverse_hessian_holder hχ L p a v hpH
  exact ⟨J,by simpa only [←hinv] using hJ⟩

end PlanarArxiv.BoundaryGeometry
