import DiskEndpointInnerProbability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner
local notation "E" => PlanarPDE.Plane

theorem actual_plane_source_masses (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) :
    (∫x in PlanarPDE.unitDisk.region,(S.v x)^(exponentP z))=2*Real.pi*physicalMassA z ∧
    (∫x in PlanarPDE.unitDisk.region,(S.u x)^(exponentQ z))=2*Real.pi*physicalMassB z := by
  have hh := PlanarPDE.DiskAllPositive.actual_solution_eq_selected z.2.1 z.2.2 S
  constructor
  · rw [←(selected_plane_source_masses z).1]
    apply setIntegral_congr_fun PlanarPDE.unitDisk.isOpen.measurableSet
    intro x hx
    exact congrArg (fun t : ℝ => t^(exponentP z)) (hh x (subset_closure hx)).2
  · rw [←(selected_plane_source_masses z).2]
    apply setIntegral_congr_fun PlanarPDE.unitDisk.isOpen.measurableSet
    intro x hx
    exact congrArg (fun t : ℝ => t^(exponentQ z)) (hh x (subset_closure hx)).1

theorem central_density_balance (z : Exponents) :
    (centralScale z)^2*(centerM z)^(exponentQ z)*centralJ z=physicalMassB z := by
  have hp : 0 < exponentP z := zero_lt_one.trans z.2.1
  have hN := (centers_pos z).2
  have he := (eq_div_iff hN.ne').mp (actual_central_fluxes z).2
  apply mul_left_cancel₀ hp.ne'
  calc
    exponentP z*((centralScale z)^2*(centerM z)^(exponentQ z)*centralJ z) =
        (centralTau z*centralJ z)*centerN z := by
      dsimp only [centralTau]
      field_simp
    _ = exponentP z*physicalMassB z := he

def physicalDensity (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) (x : E) : ℝ :=
  if centralScale z*‖x‖ < 1 then
    (centralScale z)^2*(S.u (centralScale z • x))^(exponentQ z)/
      (∫y in PlanarPDE.unitDisk.region,(S.u y)^(exponentQ z))
  else 0

/-- Exact identification with the original rescaled source probability,
including its zero extension outside the expanding physical disk. -/
theorem physicalDensity_eq (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) :
    physicalDensity z S=centralDensity z := by
  funext x
  have hε := centralScale_pos z
  have hM := (centers_pos z).1
  have hq : 0 < exponentQ z := zero_lt_one.trans z.2.2
  have hMq := Real.rpow_pos_of_pos hM (exponentQ z)
  have hJ : 0 < centralJ z := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) (actual_centralJ_lower z)
  by_cases hx : centralScale z*‖x‖ < 1
  · rw [physicalDensity,if_pos hx,centralDensity,(actual_plane_source_masses z S).2,←central_density_balance]
    have hh := PlanarPDE.DiskAllPositive.actual_solution_eq_selected z.2.1 z.2.2 S
    have hnorm : ‖centralScale z • x‖=centralScale z*‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    have hxc : centralScale z • x ∈ closure PlanarPDE.unitDisk.region := by
      simpa only [PlanarPDE.unitDisk_closure,Metric.mem_closedBall,dist_zero_right,hnorm] using hx.le
    have hu : S.u (centralScale z • x)=selectedProfileU z (centralScale z*‖x‖) := by
      simpa only [selectedSolution,selectedPlaneU,hnorm] using (hh _ hxc).1
    have hnonneg := (PlanarPDE.DiskAllPath.selected_profiles_nonnegative z
      (show centralScale z*‖x‖∈Icc 0 1 from ⟨mul_nonneg hε.le (norm_nonneg x),hx.le⟩)).1
    rw [hu,centralZ,powerSource_normalized hq hM,positivePower,max_eq_left hnonneg]
    field_simp
  · rw [physicalDensity,if_neg hx,centralDensity,
      (actual_sources_zero_tail z ‖x‖ ((div_le_iff₀ hε).mpr (by simpa only [mul_comm] using le_of_not_gt hx))).2,zero_div]

theorem actual_physical_gaussian_probability_L1 (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (S : ∀n,PlanarPDE.Solution PlanarPDE.unitDisk (exponentP (z n)) (exponentQ (z n)))
    (hN : Tendsto (fun n => centerN (z n)) atTop atTop) :
    Tendsto (fun n => ∫x : E,|physicalDensity (z n) (S n) x-Real.exp (-‖x‖^2/4)/(4*Real.pi)|)
      atTop (𝓝 0) := by
  simpa only [physicalDensity_eq] using actual_gaussian_probability_L1 z hp hq hr hN

end DiskEndpointInner
