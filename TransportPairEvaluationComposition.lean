import TransportFiniteProfileMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Set RadialShooting
namespace RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem realPairEvaluation_comp_continuousOn {s : ℝ} (a : Solution s) (ha : FiniteMass a)
    (d : ℝ → ComplexProfilePair) {U : Set ℝ} (hd : ContinuousOn d U) :
    ContinuousOn (fun z : ℝ × Plane => a.realPairEvaluation ha ‖z.2‖ (d z.1))
      (U ×ˢ univ) := by
  have hc : ContinuousOn (fun z : ℝ × Plane => (d z.1,‖z.2‖)) (U ×ˢ univ) :=
    (hd.comp continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk
      continuous_snd.norm.continuousOn
  have hh := (realPairEvaluation_joint_continuous a ha).comp_continuousOn hc
  simpa only [Function.comp_def,max_eq_left (norm_nonneg _)] using hh

end RadialPower
