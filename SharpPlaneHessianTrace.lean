import SharpHolderLinearComposition
import ProjectionActualHolderJets
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set InnerProductSpace
open scoped Topology BigOperators
namespace RadialPower.SharpSchauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The Euclidean trace on genuine second Fréchet derivatives. -/
def planeHessianTrace : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ where
  toFun H := ∑ i : Fin 2, H ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]
  map_add' H K := by simp only [_root_.add_apply, Finset.sum_add_distrib]
  map_smul' a H := by simp only [_root_.smul_apply, Finset.smul_sum, RingHom.id_apply]
  cont := by fun_prop

theorem planeHessianTrace_apply (H : E [×2]→L[ℝ] ℝ) :
    planeHessianTrace H = ∑ i : Fin 2, H (fun _ => EuclideanSpace.single i 1) := by
  change (∑ i : Fin 2, H ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl

theorem planeHessianTrace_iteratedFDeriv (u : E → ℝ) (x : E) :
    planeHessianTrace (iteratedFDeriv ℝ 2 u x) = Laplacian.laplacian u x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

theorem planeHessianTrace_iteratedFDerivWithin {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {x : E} (hx : x ∈ Ω) :
    planeHessianTrace (iteratedFDerivWithin ℝ 2 u (closure Ω) x) =
      Laplacian.laplacian u x := by
  rw [iteratedFDerivWithin_congr_set
    (Filter.eventuallyEq_univ.mpr (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure)) 2,
    iteratedFDerivWithin_univ]
  exact planeHessianTrace_iteratedFDeriv u x

end RadialPower.SharpSchauder
