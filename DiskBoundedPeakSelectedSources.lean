import DiskBoundedPeakPlanarJets
import DiskAllPositiveOriginalStatement
import DiskPolarIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting DiskRadialFamily
open scoped Topology
namespace PlanarPDE.DiskAllPath

theorem selected_profiles_nonnegative (z : Exponents) {r : ℝ} (hr : r ∈ Icc 0 1) :
    0 ≤ selectedProfileU z r ∧ 0 ≤ selectedProfileV z r := by
  have hs := selected_radius_spec z
  have hu : 0 ≤ (shooting z (selectedParameter z)).u (selectedRadius z*r) := by
    rcases lt_or_eq_of_le hr.2 with hlt | heq
    · exact (hs.2.2.2.1 _ ⟨mul_nonneg hs.1.le hr.1,by nlinarith [hs.1]⟩).1.le
    · simp only [heq,mul_one,hs.2.1,le_refl]
  have hv : 0 ≤ (shooting z (selectedParameter z)).v (selectedRadius z*r) := by
    rcases lt_or_eq_of_le hr.2 with hlt | heq
    · exact (hs.2.2.2.1 _ ⟨mul_nonneg hs.1.le hr.1,by nlinarith [hs.1]⟩).2.le
    · simp only [heq,mul_one,hs.2.2.1,le_refl]
  exact ⟨mul_nonneg (Real.rpow_nonneg hs.1.le _) hu,
    mul_nonneg (Real.rpow_nonneg hs.1.le _) hv⟩

/-- The selected regular ODE sources are the literal nonlinear PDE sources,
including the boundary radius. -/
theorem selected_sources_closed (z : Exponents) {r : ℝ} (hr : r ∈ Icc 0 1) :
    selectedSourceU z r = -(selectedProfileV z r)^(exponentP z) ∧
    selectedSourceV z r = -(selectedProfileU z r)^(exponentQ z) := by
  have hs := selected_radius_spec z
  have hA : 0 < selectedAmplitudeU z := Real.rpow_pos_of_pos hs.1 _
  have hB : 0 < selectedAmplitudeV z := Real.rpow_pos_of_pos hs.1 _
  have hu : 0 ≤ (shooting z (selectedParameter z)).u (selectedRadius z*r) :=
    (mul_nonneg_iff_of_pos_left hA).mp (selected_profiles_nonnegative z hr).1
  have hv : 0 ≤ (shooting z (selectedParameter z)).v (selectedRadius z*r) :=
    (mul_nonneg_iff_of_pos_left hB).mp (selected_profiles_nonnegative z hr).2
  have hb := scaling_power_balances (p:=exponentP z) (q:=exponentQ z) z.2.1 z.2.2 hs.1
  constructor
  · dsimp [selectedSourceU,selectedProfileV]
    rw [Real.mul_rpow hB.le hv]
    change selectedRadius z^(scalingAlpha (exponentP z) (exponentQ z)) * (selectedRadius z)^2 *
      -positivePower (exponentP z) ((shooting z (selectedParameter z)).v (selectedRadius z*r)) = _
    rw [hb.1,positivePower,max_eq_left hv]
    dsimp only [selectedAmplitudeV]
    ring
  · dsimp [selectedSourceV,selectedProfileU]
    rw [Real.mul_rpow hA.le hu]
    change selectedRadius z^(scalingBeta (exponentP z) (exponentQ z)) * (selectedRadius z)^2 *
      -positivePower (exponentQ z) ((shooting z (selectedParameter z)).u (selectedRadius z*r)) = _
    rw [hb.2,positivePower,max_eq_left hu]
    dsimp only [selectedAmplitudeU]
    ring

theorem selected_ray_profiles (z : Exponents) {e : Plane} (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    rayProfile (selectedSolution z).u e r = selectedProfileU z r ∧
    rayProfile (selectedSolution z).v e r = selectedProfileV z r := by
  simp only [rayProfile,selectedSolution,selectedPlaneU,selectedPlaneV,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hr,he,mul_one,and_self]

theorem selected_profiles_antitone (z : Exponents) :
    AntitoneOn (selectedProfileU z) (Icc 0 1) ∧ AntitoneOn (selectedProfileV z) (Icc 0 1) := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have hr := DiskAllPositive.actual_disk_radial (selectedSolution z) z.2.1 z.2.2
  have hu := (selectedSolution z).disk_profile_antitone_u hr.1 hr.2 he
  have hv := (selectedSolution z).disk_profile_antitone_v hr.1 hr.2 he
  constructor
  · intro a ha b hb hab
    simpa only [(selected_ray_profiles z he ha.1).1,(selected_ray_profiles z he hb.1).1] using hu ha hb hab
  · intro a ha b hb hab
    simpa only [(selected_ray_profiles z he ha.1).2,(selected_ray_profiles z he hb.1).2] using hv ha hb hab

theorem selected_power_sources_regular (z : Exponents) :
    (ContinuousOn (fun r => (selectedProfileV z r)^(exponentP z)) (Icc 0 1) ∧
      (∀r∈Icc 0 1,0 ≤ (selectedProfileV z r)^(exponentP z)) ∧
      AntitoneOn (fun r => (selectedProfileV z r)^(exponentP z)) (Icc 0 1)) ∧
    (ContinuousOn (fun r => (selectedProfileU z r)^(exponentQ z)) (Icc 0 1) ∧
      (∀r∈Icc 0 1,0 ≤ (selectedProfileU z r)^(exponentQ z)) ∧
      AntitoneOn (fun r => (selectedProfileU z r)^(exponentQ z)) (Icc 0 1)) := by
  have hu : ContinuousOn (selectedProfileU z) (Icc 0 1) :=
    fun r hr => ((selected_equations z).1.derivative r hr.1).continuousAt.continuousWithinAt
  have hv : ContinuousOn (selectedProfileV z) (Icc 0 1) :=
    fun r hr => ((selected_equations z).2.derivative r hr.1).continuousAt.continuousWithinAt
  have hp0 : 0 < exponentP z := zero_lt_one.trans z.2.1
  have hq0 : 0 < exponentQ z := zero_lt_one.trans z.2.2
  refine ⟨⟨?_,fun r hr => Real.rpow_nonneg (selected_profiles_nonnegative z hr).2 _,?_⟩,
    ⟨?_,fun r hr => Real.rpow_nonneg (selected_profiles_nonnegative z hr).1 _,?_⟩⟩
  · exact hv.rpow_const (fun _ _ => Or.inr hp0.le)
  · intro a ha b hb hab
    exact Real.rpow_le_rpow (selected_profiles_nonnegative z hb).2
      ((selected_profiles_antitone z).2 ha hb hab) hp0.le
  · exact hu.rpow_const (fun _ _ => Or.inr hq0.le)
  · intro a ha b hb hab
    exact Real.rpow_le_rpow (selected_profiles_nonnegative z hb).1
      ((selected_profiles_antitone z).1 ha hb hab) hq0.le

end PlanarPDE.DiskAllPath
