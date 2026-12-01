import PaperMulticoreLogMassDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
namespace PlanarArxiv.Multicore
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A genuine centered potential representation and elementary upper
bound turn the source core excess into a pointwise bound on the whole
observation disk, including the bounded inner part. -/
theorem field_log_decay_from_core_mass {M B E R m : ℝ}
    (hM : 0≤M) (hB : 0≤B) (hE : 0≤E) (hR : 0≤R) (hm : 0 ≤ m) :
    ∃C>0,∀{f u:Plane→ℝ},Integrable f→(∀z,0≤f z)→(∀z,f z≤M)→
      (∫z,f z)≤B→∀{D:ℝ},0≤D→(∀z,D<‖z‖→f z=0)→
      2*Real.pi*m≤2*(∫z in closedBall (0:Plane) R,f z)-(∫z,f z)→
      |u 0|≤M→(∀x,‖x‖≤D/2→u x≤M)→
      (∀x,‖x‖≤D/2→|u x-u 0-(1/(2*Real.pi))*(∫z,(Real.log ‖z‖-Real.log ‖x-z‖)*f z)|≤E)→
      ∀x,‖x‖≤D/2→u x≤C-m*Real.log (1+‖x‖) := by
  obtain ⟨C₀,hC₀,hpotential⟩ := centered_log_decay_from_core_mass hM hB hR
  let C := M+E+C₀+m*Real.log (1+2*(R+1))+1
  have hlog : 0≤Real.log (1+2*(R+1)) := Real.log_nonneg (by linarith)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro f u hi hn hb hmass D hD hs hcore hu0 hupper hrep x hx
  by_cases hlarge : 2*(R+1)≤‖x‖
  · have hp := hpotential hi hn hb hmass hD hs hcore x hlarge
    have he := (abs_le.mp (hrep x hx)).2
    have hcenter := (le_abs_self (u 0)).trans hu0
    dsimp [C]
    nlinarith [mul_nonneg hm hlog]
  · have hl : m*Real.log (1+‖x‖) ≤ m*Real.log (1+2*(R+1)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith [lt_of_not_ge hlarge])) hm
    dsimp [C]
    linarith [hupper x hx]

end PlanarArxiv.Multicore
