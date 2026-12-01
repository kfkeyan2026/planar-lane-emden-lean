import AllPathSourceRobinStressAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin

theorem covectorStress_sub_direction (L M : Plane →L[ℝ] ℝ) (n m : Plane) :
    covectorStress L M (n-m)=covectorStress L M n-covectorStress L M m := by
  ext j
  simp only [PiLp.sub_apply,covectorStress_coordinates,Fin.sum_univ_two]
  ring

/-- Subtracting the actual radial stresses at two centers gives the true
translation stress for their displacement. -/
theorem boundary_stress_center_difference (D : Domain) (Γ : BoundaryGaussFunctional D)
    (L M : Plane → (Plane →L[ℝ] ℝ))
    (hL : ContinuousOn L (frontier D.region)) (hM : ContinuousOn M (frontier D.region))
    (a v : Plane) :
    Γ.flux (fun x=>covectorStress (L x) (M x) v)=
      Γ.flux (fun x=>covectorStress (L x) (M x) (x-a))-
      Γ.flux (fun x=>covectorStress (L x) (M x) (x-(a+v))) := by
  rw [←Γ.sub (F := fun x=>covectorStress (L x) (M x) (x-a))
    (G := fun x=>covectorStress (L x) (M x) (x-(a+v)))
    (covectorStress_continuousOn hL hM (continuousOn_id.sub continuousOn_const))
    (covectorStress_continuousOn hL hM (continuousOn_id.sub continuousOn_const))]
  apply Γ.congr
  intro x _hx
  dsimp only
  rw [←covectorStress_sub_direction]
  congr 1
  abel

end PlanarPDE.AllPathSourceRobin
