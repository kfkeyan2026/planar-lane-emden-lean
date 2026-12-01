import DiskCompactRatioFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.DiskCompactRatio
open ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem radial_mass_eq_of_closed_agreement {f g : E→ℝ}
    (h : EqOn f g (closure PlanarPDE.unitDisk.region)) {e : E} (he : ‖e‖=1) (m : ℝ) :
    radialMass (fun r=>(rayProfile f e r)^m) 1=
      radialMass (fun r=>(rayProfile g e r)^m) 1 := by
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hr
  have hx : r • e∈closure PlanarPDE.unitDisk.region := by
    rw [PlanarPDE.unitDisk_closure,Metric.mem_closedBall,dist_zero_right,norm_ray he hr'.1]
    exact hr'.2
  simp only [rayProfile,h hx]

/-- Every actual positive disk solution equals the exact matched physical
cell on the whole closed disk, and has its exact central values and masses. -/
theorem centered_matching_representation {p q s L : ℝ}
    (hp : 1<p) (hq : 1<q) (hs : -q<s) (a : PowerSolution p q s)
    (hmatchU : q+tailC a-massA a*L=0)
    (hmatchV : p+tailD a-massB a*L=0)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk p q) :
    (∀ x∈closure PlanarPDE.unitDisk.region,
      S.u x=(amplitudeU p q L/q)*(q+a.u (Real.exp L*‖x‖)) ∧
      S.v x=(amplitudeV p q L/p)*(p+a.v (Real.exp L*‖x‖))) ∧
    S.u 0=amplitudeU p q L*(1+s/q) ∧ S.v 0=amplitudeV p q L ∧
    ∀ e:E, ‖e‖=1 →
      radialMass (fun r=>(rayProfile S.v e r)^p) 1=amplitudeU p q L*massA a/q ∧
      radialMass (fun r=>(rayProfile S.u e r)^q) 1=amplitudeV p q L*massB a/p := by
  obtain ⟨T,hTu,hTv,_hCu,_hCv,_hru,_hrv,hcentu,hcentv,_huniq⟩ :=
    centered_matching_solution hp hq hs a hmatchU hmatchV
  have heq := PlanarPDE.DiskAllPositive.disk_all_positive_uniqueness hp hq S T
  have hzero : (0:E)∈closure PlanarPDE.unitDisk.region := subset_closure (Metric.mem_ball_self (by norm_num))
  refine ⟨?_,(heq 0 hzero).1.trans hcentu,(heq 0 hzero).2.trans hcentv,?_⟩
  · intro x hx
    simpa only [hTu,hTv] using heq x hx
  · intro e he
    have hflux := centered_matching_source_fluxes hp hq hs a hmatchU hmatchV T hTu hTv he
    have hmu := radial_mass_eq_of_closed_agreement (fun x hx=>(heq x hx).2) he p
    have hmv := radial_mass_eq_of_closed_agreement (fun x hx=>(heq x hx).1) he q
    exact ⟨hmu.trans hflux.1,hmv.trans hflux.2⟩

end RadialPower.DiskCompactRatio
