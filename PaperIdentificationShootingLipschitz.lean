import PaperIdentificationMassCoordinateLipschitz

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped ContDiff
namespace PlanarArxiv.Multicore
open RadialPower RadialShooting

theorem original_massB_lipschitz {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) :
    ∃C>0,∀s∈Icc l u,∀t∈Icc l u,
      |shootingMassB globalSolution s-shootingMassB globalSolution t|≤C*|s-t| := by
  have hc:ContinuousOn (deriv (shootingMassB globalSolution)) (Icc l u):=by
    intro s hs
    exact (((shooting_masses_contDiffAt globalSolution (hJ.finite hs)).2).derivWithin
      (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|B|+1,by positivity,?_⟩
  intro s hs t ht
  have hd (z:ℝ) (hz:z∈Icc l u):DifferentiableAt ℝ (shootingMassB globalSolution) z:=
    ((shooting_masses_contDiffAt globalSolution (hJ.finite hz)).2).differentiableAt (by simp)
  have hb (z:ℝ) (hz:z∈Icc l u):‖deriv (shootingMassB globalSolution) z‖≤|B|+1:=
    (hB z hz).trans (by linarith [le_abs_self B])
  simpa only [Real.norm_eq_abs] using
    (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le hd hb ht hs

end PlanarArxiv.Multicore
