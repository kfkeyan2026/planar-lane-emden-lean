import ProjectionBoundaryCutoff
import ProjectionWeakPhysicalDirichlet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionCell
open ProjectionSpatial ProjectionTail

/-- Smoothness of the actual physical remainder at every noncentral point,
with no artificial global smoothness hypothesis on the radial profile. -/
theorem physical_remainders_contDiffAt_three {p κ s : ℝ}
    (a : PowerSolution p (κ*p) s) (hp : 1 < p) (hq : 1 < κ*p)
    (ell : ℝ) (ξ x : Plane) (hx : x ≠ ξ) :
    ContDiffAt ℝ 3 (physicalRemainderU a ell ξ) x ∧
    ContDiffAt ℝ 3 (physicalRemainderV a ell ξ) x := by
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  have hδ : 0 < δ := Real.exp_pos _
  have hne : x-ξ ≠ 0 := sub_ne_zero.mpr hx
  have hr : 0 < ‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr hne) hδ
  have hn : ContDiffAt ℝ 3 (fun y : Plane => ‖y-ξ‖/δ) x :=
    ((contDiffAt_norm ℝ hne).comp x (contDiffAt_id.sub contDiffAt_const)).div_const δ
  obtain ⟨hu,hv⟩ := powerSolution_contDiffAt_three a hp hq hr
  have hl : ContDiffAt ℝ 3 (fun y : Plane => Real.log (‖y-ξ‖/δ)) x :=
    hn.log hr.ne'
  have hU : ContDiffAt ℝ 3
      (fun y : Plane => (amplitudeU p (κ*p) L/(κ*p))*
        (a.u (‖y-ξ‖/δ)+massA a*Real.log (‖y-ξ‖/δ)-tailC a)) x :=
    contDiffAt_const.mul (((hu.comp x hn).add (contDiffAt_const.mul hl)).sub contDiffAt_const)
  have hV : ContDiffAt ℝ 3
      (fun y : Plane => (amplitudeV p (κ*p) L/p)*
        (a.v (‖y-ξ‖/δ)+massB a*Real.log (‖y-ξ‖/δ)-tailD a)) x :=
    contDiffAt_const.mul (((hv.comp x hn).add (contDiffAt_const.mul hl)).sub contDiffAt_const)
  exact ⟨hU,hV⟩

/-- An explicit globally C3 lifting with exactly the physical remainder on
the full boundary. The centre singularity is removed by a genuine bump. -/
theorem physical_remainders_lifting {Ω : Set Plane} (hΩ : IsOpen Ω)
    {p κ s : ℝ} (a : PowerSolution p (κ*p) s) (hp : 1 < p) (hq : 1 < κ*p)
    (ell : ℝ) (ξ : Plane) {d : ℝ} (hd : 0 < d) (hball : Metric.ball ξ d ⊆ Ω) :
    let F := fun x => exteriorCutoff ξ d hd x * physicalRemainderU a ell ξ x
    let G := fun x => exteriorCutoff ξ d hd x * physicalRemainderV a ell ξ x
    ContDiff ℝ 3 F ∧ ContDiff ℝ 3 G ∧
      EqOn F (physicalRemainderU a ell ξ) (frontier Ω) ∧
      EqOn G (physicalRemainderV a ell ξ) (frontier Ω) := by
  refine ⟨exterior_product_contDiff hd (fun x hx =>
    (physical_remainders_contDiffAt_three a hp hq ell ξ x hx).1),
    exterior_product_contDiff hd (fun x hx =>
    (physical_remainders_contDiffAt_three a hp hq ell ξ x hx).2),?_,?_⟩
  · exact exterior_product_eq_on_boundary hΩ hd hball _
  · exact exterior_product_eq_on_boundary hΩ hd hball _

/-- Weak harmonic errors with the actual physical remainder as their lifted
boundary datum exist on the original bounded open domain. -/
theorem weak_physical_remainders_replacements {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p κ s : ℝ} (a : PowerSolution p (κ*p) s) (hp : 1 < p) (hq : 1 < κ*p)
    (ell : ℝ) (ξ : Plane) {d : ℝ} (hd : 0 < d) (hball : Metric.ball ξ d ⊆ Ω) :
    let F := fun x => exteriorCutoff ξ d hd x * physicalRemainderU a ell ξ x
    let G := fun x => exteriorCutoff ξ d hd x * physicalRemainderV a ell ξ x
    ∃ hU hV : Plane → ℝ,
      ProjectionWeak.IsWeakHarmonic Ω hU ∧ ProjectionWeak.IsWeakHarmonic Ω hV ∧
      DeGiorgi.MemW01p 2 (fun x => hU x-F x) Ω ∧
      DeGiorgi.MemW01p 2 (fun x => hV x-G x) Ω ∧
      EqOn F (physicalRemainderU a ell ξ) (frontier Ω) ∧
      EqOn G (physicalRemainderV a ell ξ) (frontier Ω) := by
  obtain ⟨hF,hG,hFb,hGb⟩ := physical_remainders_lifting hΩ a hp hq ell ξ hd hball
  obtain ⟨hU,hHU,hTU,_⟩ := ProjectionWeak.weak_harmonic_replacement_of_contDiff_one
    hΩ hΩb (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
  obtain ⟨hV,hHV,hTV,_⟩ := ProjectionWeak.weak_harmonic_replacement_of_contDiff_one
    hΩ hΩb (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
  exact ⟨hU,hV,hHU,hHV,hTU,hTV,hFb,hGb⟩

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionCell.physical_remainders_contDiffAt_three
#print axioms RadialPower.ProjectionCell.physical_remainders_lifting
#print axioms RadialPower.ProjectionCell.weak_physical_remainders_replacements
