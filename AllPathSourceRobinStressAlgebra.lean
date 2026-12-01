import AllPathSourceRobinClosedStress
import AllPathSourceRobinDomainFunctional

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations

def covectorStress (L M : Plane →L[ℝ] ℝ) (n : Plane) : Plane :=
  crossStress ((toDual ℝ Plane).symm L) ((toDual ℝ Plane).symm M) n

theorem riesz_coordinate (L : Plane →L[ℝ] ℝ) (i : Fin 2) :
    ((toDual ℝ Plane).symm L) i=L (EuclideanSpace.single i 1) := by
  have hh := (toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i (1:ℝ)) (y := L))
  have hstar (t : ℝ) : (starRingEnd ℝ) t=t := rfl
  simpa only [EuclideanSpace.inner_single_right,hstar,one_mul] using hh

theorem covectorStress_coordinates (L M : Plane →L[ℝ] ℝ) (n : Plane) (j : Fin 2) :
    covectorStress L M n j = ∑ i : Fin 2,n i*(
      L (EuclideanSpace.single i 1)*M (EuclideanSpace.single j 1)+
      M (EuclideanSpace.single i 1)*L (EuclideanSpace.single j 1)-
      if i=j then ∑ k : Fin 2,L (EuclideanSpace.single k 1)*M (EuclideanSpace.single k 1) else 0) := by
  simp only [covectorStress,crossStress,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,Fin.sum_univ_two,
    riesz_coordinate]
  fin_cases j <;> simp <;> ring

theorem closedRadialStress_eq_covectorStress (Ω : Set Plane) {p q : ℝ}
    (hp : 0<p) (hq : 0<q) (u v : Plane → ℝ) (ξ x : Plane)
    (hu : u x=0) (hv : v x=0) :
    closedRadialStress Ω p q u v ξ x =
      covectorStress (fderivWithin ℝ u (closure Ω) x) (fderivWithin ℝ v (closure Ω) x) (x-ξ) := by
  have he : nonlinearEnergy p q u v x=0 := by
    simp [nonlinearEnergy,hu,hv,Real.zero_rpow (by linarith : q+1≠0),
      Real.zero_rpow (by linarith : p+1≠0)]
  ext j
  rw [covectorStress_coordinates]
  simp only [closedRadialStress,closedStressEntry,closedPartial,he,ite_self,add_zero,
    Fin.sum_univ_two,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  fin_cases j <;> simp [EuclideanSpace.single]

theorem covectorStress_norm_le (L M : Plane →L[ℝ] ℝ) (n : Plane) :
    ‖covectorStress L M n‖≤3*‖L‖*‖M‖*‖n‖ := by
  simpa only [covectorStress,(toDual ℝ Plane).symm.norm_map] using
    crossStress_norm_le ((toDual ℝ Plane).symm L) ((toDual ℝ Plane).symm M) n

theorem covectorStress_difference_norm_le (L M L₀ M₀ : Plane →L[ℝ] ℝ) (n : Plane) :
    ‖covectorStress L M n-covectorStress L₀ M₀ n‖≤
      3*(‖L-L₀‖*‖M‖+‖L₀‖*‖M-M₀‖)*‖n‖ := by
  have hh := crossStress_difference_norm_le ((toDual ℝ Plane).symm L) ((toDual ℝ Plane).symm M)
    ((toDual ℝ Plane).symm L₀) ((toDual ℝ Plane).symm M₀) n
  simpa only [←map_sub,(toDual ℝ Plane).symm.norm_map,covectorStress] using hh

theorem covectorStress_smul (L M : Plane →L[ℝ] ℝ) (a b : ℝ) (n : Plane) :
    covectorStress (a • L) (b • M) n = (a*b) • covectorStress L M n := by
  ext j
  rw [covectorStress_coordinates]
  simp only [PiLp.smul_apply,smul_eq_mul,covectorStress_coordinates,
    _root_.smul_apply,Fin.sum_univ_two]
  fin_cases j <;> simp <;> ring

theorem covectorStress_continuousOn {S : Set Plane} {L M : Plane → (Plane →L[ℝ] ℝ)}
    {n : Plane → Plane} (hL : ContinuousOn L S) (hM : ContinuousOn M S)
    (hn : ContinuousOn n S) : ContinuousOn (fun x=>covectorStress (L x) (M x) (n x)) S := by
  have hc (j : Fin 2) : ContinuousOn (fun x=>covectorStress (L x) (M x) (n x) j) S := by
    simp_rw [covectorStress_coordinates]
    apply continuousOn_finsetSum
    intro i _
    have hni : ContinuousOn (fun x=>n x i) S :=
      (PiLp.proj 2 (fun _ : Fin 2=>ℝ) i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hn
    apply hni.mul
    have hLi (k : Fin 2) : ContinuousOn (fun x=>L x (EuclideanSpace.single k 1)) S :=
      hL.clm_apply continuousOn_const
    have hMi (k : Fin 2) : ContinuousOn (fun x=>M x (EuclideanSpace.single k 1)) S :=
      hM.clm_apply continuousOn_const
    have hadd := ((hLi i).mul (hMi j)).add ((hMi i).mul (hLi j))
    by_cases hij : i=j
    · simp only [hij,ite_true] at *
      exact hadd.sub (continuousOn_finsetSum _ (fun k _=>(hLi k).mul (hMi k)))
    · simp only [hij,ite_false,sub_zero]
      exact hadd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp_continuousOn
    (continuousOn_pi.mpr hc)

end PlanarPDE.AllPathSourceRobin

