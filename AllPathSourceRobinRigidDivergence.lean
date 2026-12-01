import NormalizedBoundaryRigidTube
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Basis.Fin

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectionBoundaryGeometry NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)

def planarDivergence (F : V → V) (x : V) : ℝ :=
  (fderiv ℝ F x (EuclideanSpace.single 0 1)) 0 +
    (fderiv ℝ F x (EuclideanSpace.single 1 1)) 1

theorem planar_clm_trace (L : V →L[ℝ] V) :
    LinearMap.trace ℝ V L.toLinearMap =
      L (EuclideanSpace.single 0 1) 0+L (EuclideanSpace.single 1 1) 1 := by
  rw [LinearMap.trace_eq_sum_inner L.toLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ),
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem product_clm_trace (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.trace ℝ (ℝ × ℝ) L.toLinearMap = (L (1,0)).1+(L (0,1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ)]
  simp [Matrix.trace,LinearMap.toMatrix_apply,Fin.sum_univ_two,
    Module.Basis.coe_finTwoProd_repr]

def rigidVectorPullback (e : V ≃ₗᵢ[ℝ] V) (a : V) (F : V → V) (z : ℝ × ℝ) : ℝ × ℝ :=
  coordinatesToPlane.symm (e.symm (F (Rigid.chart e a (coordinatesToPlane z))))

/-- Ordinary divergence is unchanged by the true rigid chart, including
the inverse rotation on the vector field. This is trace conjugacy. -/
theorem rigid_vector_divergence (e : V ≃ₗᵢ[ℝ] V) (a : V) {F : V → V}
    {z : ℝ × ℝ} (hF : DifferentiableAt ℝ F (Rigid.chart e a (coordinatesToPlane z))) :
    (fderiv ℝ (fun w => (rigidVectorPullback e a F w).1) z (1,0))+
      (fderiv ℝ (fun w => (rigidVectorPullback e a F w).2) z (0,1)) =
      planarDivergence F (Rigid.chart e a (coordinatesToPlane z)) := by
  let T : (ℝ × ℝ) ≃L[ℝ] V := coordinatesToPlane.trans e.toContinuousLinearEquiv
  let L := fderiv ℝ F (Rigid.chart e a (coordinatesToPlane z))
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    T.symm.toContinuousLinearMap.comp (L.comp T.toContinuousLinearMap)
  have hT : HasFDerivAt (fun w : ℝ × ℝ => T w+a) T.toContinuousLinearMap z :=
    T.toContinuousLinearMap.hasFDerivAt.add_const a
  have hA : HasFDerivAt (rigidVectorPullback e a F) A z := by
    exact T.symm.toContinuousLinearMap.hasFDerivAt.comp z (hF.hasFDerivAt.comp z hT)
  rw [hA.fst.fderiv,hA.snd.fderiv]
  change (A (1,0)).1+(A (0,1)).2 = _
  rw [←product_clm_trace A]
  have he : A.toLinearMap = T.toLinearEquiv.symm.conj L.toLinearMap := rfl
  rw [he,LinearMap.trace_conj',planar_clm_trace]
  rfl

def rigidCoordinateHomeomorph (e : V ≃ₗᵢ[ℝ] V) (a : V) : (ℝ × ℝ) ≃ₜ V :=
  coordinatesToPlane.toHomeomorph.trans (Rigid.chart e a)

theorem rigidCoordinateHomeomorph_measurePreserving (e : V ≃ₗᵢ[ℝ] V) (a : V) :
    MeasurePreserving (rigidCoordinateHomeomorph e a) volume volume := by
  have hc : MeasurePreserving coordinatesToPlane volume volume :=
    MeasurePreserving.symm coordinatesToPlane.symm.toHomeomorph.toMeasurableEquiv
      plane_coordinates_measurePreserving
  exact (Rigid.chart_measurePreserving e a).comp hc

end PlanarPDE.AllPathSourceRobin
