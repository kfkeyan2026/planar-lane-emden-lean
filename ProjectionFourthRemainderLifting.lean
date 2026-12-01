import ProjectionRemainderLifting
import ProjectionActualFourthTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial

/-- Smoothness of the actual physical remainder at every noncentral point,
with no artificial global smoothness hypothesis on the radial profile. -/
theorem physical_remainders_contDiffAt_four {p κ s : ℝ}
    (a : PowerSolution p (κ*p) s) (hp : 2 < p) (hq : 2 < κ*p)
    (ell : ℝ) (ξ x : Plane) (hx : x ≠ ξ) :
    ContDiffAt ℝ 4 (physicalRemainderU a ell ξ) x ∧
    ContDiffAt ℝ 4 (physicalRemainderV a ell ξ) x := by
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  have hδ : 0 < δ := Real.exp_pos _
  have hne : x-ξ ≠ 0 := sub_ne_zero.mpr hx
  have hr : 0 < ‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr hne) hδ
  have hn : ContDiffAt ℝ 4 (fun y : Plane => ‖y-ξ‖/δ) x :=
    ((contDiffAt_norm ℝ hne).comp x (contDiffAt_id.sub contDiffAt_const)).div_const δ
  obtain ⟨hu,hv⟩ := powerSolution_contDiffAt_four a hp hq hr
  have hl : ContDiffAt ℝ 4 (fun y : Plane => Real.log (‖y-ξ‖/δ)) x :=
    hn.log hr.ne'
  have hU : ContDiffAt ℝ 4
      (fun y : Plane => (amplitudeU p (κ*p) L/(κ*p))*
        (a.u (‖y-ξ‖/δ)+massA a*Real.log (‖y-ξ‖/δ)-tailC a)) x :=
    contDiffAt_const.mul (((hu.comp x hn).add (contDiffAt_const.mul hl)).sub contDiffAt_const)
  have hV : ContDiffAt ℝ 4
      (fun y : Plane => (amplitudeV p (κ*p) L/p)*
        (a.v (‖y-ξ‖/δ)+massB a*Real.log (‖y-ξ‖/δ)-tailD a)) x :=
    contDiffAt_const.mul (((hv.comp x hn).add (contDiffAt_const.mul hl)).sub contDiffAt_const)
  exact ⟨hU,hV⟩

/-- An explicit globally C4 lifting with exactly the physical remainder on
the full boundary. The centre singularity is removed by a genuine bump. -/
theorem physical_remainders_four_lifting {Ω : Set Plane} (hΩ : IsOpen Ω)
    {p κ s : ℝ} (a : PowerSolution p (κ*p) s) (hp : 2 < p) (hq : 2 < κ*p)
    (ell : ℝ) (ξ : Plane) {d : ℝ} (hd : 0 < d) (hball : Metric.ball ξ d ⊆ Ω) :
    let F := fun x => exteriorCutoff ξ d hd x * physicalRemainderU a ell ξ x
    let G := fun x => exteriorCutoff ξ d hd x * physicalRemainderV a ell ξ x
    ContDiff ℝ 4 F ∧ ContDiff ℝ 4 G ∧
      EqOn F (physicalRemainderU a ell ξ) (frontier Ω) ∧
      EqOn G (physicalRemainderV a ell ξ) (frontier Ω) := by
  refine ⟨exterior_product_contDiff hd (fun x hx =>
    (physical_remainders_contDiffAt_four a hp hq ell ξ x hx).1),
    exterior_product_contDiff hd (fun x hx =>
    (physical_remainders_contDiffAt_four a hp hq ell ξ x hx).2),?_,?_⟩
  · exact exterior_product_eq_on_boundary hΩ hd hball _
  · exact exterior_product_eq_on_boundary hΩ hd hball _


end RadialPower.ProjectionCell
