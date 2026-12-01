import DiskBoundedPeakExteriorEstimates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting DiskRadialFamily
open scoped Topology
namespace PlanarPDE.DiskAllPath

/-- Both actual radial source masses have a single uniform exponent budget. -/
theorem selected_source_mass_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, ∀ hp : 2 ≤ p, ∀ hq : 2 ≤ q,
      let z : Exponents := ⟨(p,q),by linarith,by linarith⟩;
      radialMass (fun r => (selectedProfileV z r)^p) 1 ≤ C/min p q ∧
      radialMass (fun r => (selectedProfileU z r)^q) 1 ≤ C/min p q := by
  obtain ⟨C,hC,hbound⟩ := actual_disk_source_mass_bound
  refine ⟨C,hC,?_⟩
  intro p q hp hq z
  have hb := hbound p q hp hq (selectedSolution z)
  have hr := DiskAllPositive.actual_disk_radial (selectedSolution z) z.2.1 z.2.2
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have hru := disk_integral_radial hr.1 he (fun t => t^q) (r:=1) (by norm_num) le_rfl
  have hrv := disk_integral_radial hr.2 he (fun t => t^p) (r:=1) (by norm_num) le_rfl
  have heU : radialMass (fun r => (rayProfile (selectedSolution z).u e r)^q) 1 =
      radialMass (fun r => (selectedProfileU z r)^q) 1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    dsimp only
    rw [(selected_ray_profiles z he ht.1).1]
  have heV : radialMass (fun r => (rayProfile (selectedSolution z).v e r)^p) 1 =
      radialMass (fun r => (selectedProfileV z r)^p) 1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    dsimp only
    rw [(selected_ray_profiles z he ht.1).2]
  rw [heU] at hru
  rw [heV] at hrv
  change (∫x in unitDisk.region,((selectedSolution z).u x)^q) = _ at hru
  change (∫x in unitDisk.region,((selectedSolution z).v x)^p) = _ at hrv
  rw [hru,hrv] at hb
  have hreg := selected_power_sources_regular z
  have hmu := (radial_source_le_total_mass hreg.2.1 hreg.2.2.1 hreg.2.2.2
    (by norm_num : (0:ℝ)<1) le_rfl).1
  have hmv := (radial_source_le_total_mass hreg.1.1 hreg.1.2.1 hreg.1.2.2
    (by norm_num : (0:ℝ)<1) le_rfl).1
  change 0 ≤ radialMass (fun r => (selectedProfileU z r)^q) 1 at hmu
  change 0 ≤ radialMass (fun r => (selectedProfileV z r)^p) 1 at hmv
  have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  constructor <;> nlinarith

/-- True ordinary planar C2 estimates for the canonical global extension
of the same actual disk solution, uniformly on every closed annulus. -/
theorem selected_exterior_C2_budget {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, ∀ hp : 2 ≤ p, ∀ hq : 2 ≤ q,
      let z : Exponents := ⟨(p,q),by linarith,by linarith⟩;
      ∀ x : Plane, ρ ≤ ‖x‖ → ‖x‖ ≤ 1 →
        |selectedPlaneU z x| + |selectedPlaneV z x| +
        ‖fderiv ℝ (selectedPlaneU z) x‖ + ‖fderiv ℝ (selectedPlaneV z) x‖ +
        ‖fderiv ℝ (fderiv ℝ (selectedPlaneU z)) x‖ +
        ‖fderiv ℝ (fderiv ℝ (selectedPlaneV z)) x‖ ≤ C/min p q := by
  obtain ⟨C,hC,hbound⟩ := selected_source_mass_budget
  refine ⟨14*C/ρ^2,by positivity,?_⟩
  intro p q hp hq z x hx hx1
  have hb := hbound p q hp hq
  change radialMass (fun r => (selectedProfileV z r)^p) 1 ≤ C/min p q ∧
    radialMass (fun r => (selectedProfileU z r)^q) 1 ≤ C/min p q at hb
  have hreg := selected_power_sources_regular z
  have heq := selected_equations z
  have hs := selected_initial_slopes z
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := selected_source_remainders z
  have hwU : selectedProfileU z 1 = 0 := by
    simp only [selectedProfileU,mul_one,(selected_radius_spec z).2.1,mul_zero]
  have hwV : selectedProfileV z 1 = 0 := by
    simp only [selectedProfileV,mul_one,(selected_radius_spec z).2.2.1,mul_zero]
  have hu := radial_exterior_C2_bound heq.1 hs.1 hwU hM hreg.1.1 hreg.1.2.1
    hreg.1.2.2 (fun r hr => (selected_sources_closed z hr).1) hρ hρ1 hx hx1
  have hv := radial_exterior_C2_bound heq.2 hs.2 hwV hN hreg.2.1 hreg.2.2.1
    hreg.2.2.2 (fun r hr => (selected_sources_closed z hr).2) hρ hρ1 hx hx1
  have hbu := div_le_div_of_nonneg_right hb.1 (sq_nonneg ρ)
  have hbv := div_le_div_of_nonneg_right hb.2 (sq_nonneg ρ)
  have hid : 14*(C/min p q/ρ^2) = (14*C/ρ^2)/min p q := by ring
  rw [←hid]
  change |selectedPlaneU z x| + ‖fderiv ℝ (selectedPlaneU z) x‖ +
    ‖fderiv ℝ (fderiv ℝ (selectedPlaneU z)) x‖ ≤
      7*(radialMass (fun r => (selectedProfileV z r)^p) 1/ρ^2) at hu
  change |selectedPlaneV z x| + ‖fderiv ℝ (selectedPlaneV z) x‖ +
    ‖fderiv ℝ (fderiv ℝ (selectedPlaneV z)) x‖ ≤
      7*(radialMass (fun r => (selectedProfileU z r)^q) 1/ρ^2) at hv
  linarith only [hu,hv,hbu,hbv]

end PlanarPDE.DiskAllPath
