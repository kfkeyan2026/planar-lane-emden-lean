import TransportRadialMassAverageJoint
import FinitePowerExistence
import MatchingJointFromPartials

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff

namespace RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Genuine radial equations give the missing continuous spatial partial,
including the centre; only the already constructed parameter partial is used. -/
theorem power_profile_joint_C1_of_parameter_partial
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a : ∀ s, PowerSolution p q s) {U : Set ℝ} (hU : IsOpen U)
    (d : ℝ × Plane → ℝ × ℝ)
    (hc : ContinuousOn (fun z : ℝ × Plane =>
      ((a z.1).u ‖z.2‖, (a z.1).v ‖z.2‖)) (U ×ˢ univ))
    (hd : ContinuousOn d (U ×ˢ univ))
    (hder : ∀ z ∈ U ×ˢ (univ : Set Plane), HasDerivAt
      (fun s => ((a s).u ‖z.2‖, (a s).v ‖z.2‖)) (d z) z.1) :
    ContDiffOn ℝ 1 (fun z : ℝ × Plane =>
      ((a z.1).u ‖z.2‖, (a z.1).v ‖z.2‖)) (U ×ˢ univ) := by
  let fU := fun s r => -powerSource p ((a s).v r)
  let fV := fun s r => -powerSource q ((a s).u r)
  have hfU : ContinuousOn (fun z : ℝ × Plane => fU z.1 ‖z.2‖) (U ×ˢ univ) :=
    ((powerSource_continuous hp).comp_continuousOn hc.snd).neg
  have hfV : ContinuousOn (fun z : ℝ × Plane => fV z.1 ‖z.2‖) (U ×ˢ univ) :=
    ((powerSource_continuous hq).comp_continuousOn hc.fst).neg
  have hmU := massAverage_radial_joint_continuousOn fU hfU
  have hmV := massAverage_radial_joint_continuousOn fV hfV
  let Dσ : ℝ × Plane → ℝ →L[ℝ] (ℝ × ℝ) := fun z =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (d z)
  let Dy : ℝ × Plane → Plane →L[ℝ] (ℝ × ℝ) := fun z =>
    (massAverage (fU z.1) ‖z.2‖ • innerSL ℝ z.2).prod
      (massAverage (fV z.1) ‖z.2‖ • innerSL ℝ z.2)
  have hi : ContinuousOn (fun z : ℝ × Plane => innerSL ℝ z.2) (U ×ˢ univ) :=
    (innerSL ℝ).continuous.comp_continuousOn continuous_snd.continuousOn
  have hDσ : ContinuousOn Dσ (U ×ˢ univ) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℝ) (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hd
  have hDy : ContinuousOn Dy (U ×ˢ univ) :=
    (ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ :
      ((Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) ≃L[ℝ] (Plane →L[ℝ] ℝ × ℝ)).continuous.comp_continuousOn
      ((hmU.smul hi).prodMk (hmV.smul hi))
  refine (MatchingGreen.joint_C1_of_continuous_partials hU isOpen_univ
    (a := Dσ) (b := Dy) ?_ ?_ hDσ hDy).1
  · intro z hz
    exact (hder z hz).hasFDerivAt
  · intro z _hz
    exact ((a z.1).equation_u.radial_hasFDerivAt_massAverage
      (a z.1).initial_du z.2).prodMk
      ((a z.1).equation_v.radial_hasFDerivAt_massAverage (a z.1).initial_dv z.2)

end RadialPower
