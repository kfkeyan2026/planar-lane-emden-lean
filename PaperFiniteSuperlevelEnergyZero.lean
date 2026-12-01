import PaperFiniteSuperlevelGreenLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

theorem solution_energy_le_peak_source (D : Domain) {p q M:ℝ}
    (hp:1<p) (hq:1<q) (Z:Solution D p q)
    (hv:∀x∈D.region,Z.v x ≤ M) :
    solutionEnergy Z ≤ M*(∫x in D.region,(Z.v x)^p) := by
  have he := (LevelTest.solution_energy D hp hq Z).2.1
  change solutionEnergy Z=(∫x in D.region,(Z.v x)^(p+1)) at he
  rw [he,←integral_const_mul]
  apply integral_mono_ae
    (domain_positive_power_integrable D Z.continuous_v (by linarith : 0<p+1))
    ((domain_positive_power_integrable D Z.continuous_v (by linarith : 0<p)).const_mul M)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [Real.rpow_add_one (Z.positive_v x hx).ne']
  exact mul_le_mul_of_nonneg_left (hv x hx) (Real.rpow_nonneg (Z.positive_v x hx).le _) |>.trans_eq (mul_comm _ _)

theorem finite_superlevel_energy_zero (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu : ∀n,∀x∈D.region,(Z n).u x ≤ M) (hv : ∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F : Finset (closure D.region)) (hF : ∀a∈F,(a:Plane)∈D.region)
    (hfinite : FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v)) :
    Tendsto (fun n=>solutionEnergy (Z n)) atTop (𝓝 0) := by
  have hsource := finite_superlevel_source_integral_zero D hg hconn p q hp hq hpt hqt Z hM hu hv F hF hfinite
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hsource.const_mul M)
  · filter_upwards [hpt.eventually_gt_atTop 1,hqt.eventually_gt_atTop 1] with n hpn hqn
    have he := (LevelTest.solution_energy D hpn hqn (Z n)).2.1
    change solutionEnergy (Z n)=_ at he
    rw [he]
    exact setIntegral_nonneg D.isOpen.measurableSet
      (fun x hx=>Real.rpow_nonneg ((Z n).positive_v x hx).le _)
  · filter_upwards [hpt.eventually_gt_atTop 1,hqt.eventually_gt_atTop 1] with n hpn hqn
    exact solution_energy_le_peak_source D hpn hqn (Z n) (hv n)

end PlanarArxiv.Concentration
