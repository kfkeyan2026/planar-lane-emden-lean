import LinearDilationCoreBound
import LinearDilationAnnulusDerivative
import LinearPhysicalDiskGreen
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
namespace RadialPower.ProjectedLinear
open Geometric ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Common constants precede every matched cell and every concentration
center. Both the core test bound and its actual boundary derivatives are
derived from the finite radial solutions and the genuine parameter shift. -/
theorem uniform_matched_dilation_bounds {k₀ k₁ m l u E R : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E) (hR : 0 < R) :
    ∃P C D : ℝ,0<P ∧ 0<C ∧ 0<D ∧ ∀p κ : ℝ,
      P≤p → κ∈Icc k₀ k₁ → 2<p ∧ 2<κ*p ∧
      ∀hp : 1<p,∀hq : 1<κ*p,∀t ell : ℝ,|t|≤E → |ell|≤E → ∀ξ : Plane,
      (∀x∈Metric.closedBall ξ R,
        |matchedDilationU p κ hp hq t ell ξ x|+|matchedDilationV p κ hp hq t ell ξ x|≤C) ∧
      (∀θ : ℝ,‖fderiv ℝ (matchedDilationU p κ hp hq t ell ξ) (physicalCircle ξ R θ)‖+
        ‖fderiv ℝ (matchedDilationV p κ hp hq t ell ξ) (physicalCircle ξ R θ)‖≤D/p) := by
  obtain ⟨P₀,C,hP₀,hC,hcore⟩ := actual_physical_dilations_core_bound (R:=R) hJ hk₀ hk hm hE
  obtain ⟨P₁,D,hP₁,hD,hderiv⟩ := actual_physical_dilations_annulus_derivative (R:=R) hJ hk₀ hk hm hR hE
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₀ (max P₁ P₂),C,D,hP₀.trans_le (le_max_left _ _),hC,hD,?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hpP
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hzero : |(0:ℝ)|≤E := by simpa using hE
  obtain ⟨hp2,hq2,_⟩ := hderiv p κ (massRatioParameter globalSolution κ) 0 hp₁ hκ
    (by simpa using hshift p κ 0 hp₂ hκ hzero) hzero
  refine ⟨hp2,hq2,?_⟩
  intro hp hq t ell ht hell ξ
  have hs := hshift p κ t hp₂ hκ ht
  have hc := (hcore p κ _ ell hp₀ hκ hs hell).2.2 (matchedProfile p κ t hp hq) ξ
  have hd := (hderiv p κ _ ell hp₁ hκ hs hell).2.2 (matchedProfile p κ t hp hq) ξ
  constructor
  · intro x hx
    exact hc x (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx)
  · intro θ
    have hr := physicalCircle_radius ξ hR.le θ
    exact hd _ hr.ge hr.le

end RadialPower.ProjectedLinear
