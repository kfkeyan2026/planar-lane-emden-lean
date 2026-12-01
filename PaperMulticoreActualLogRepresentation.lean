import PaperMulticoreNormalizedPotential
import PaperMulticoreTotalSourceBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

/-- The actual same-center normalized pair has the two centered
logarithmic representations with a common bounded error on the growing
rho disk. The integration disk is precisely the moving 2rho core. -/
theorem actual_centered_log_representation (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n)) :
    ∃C>0,∀ᶠn in atTop,∀y:Plane,‖y‖≤(R/4)/peakScale Z ξ n→
      |peakNormalizedU Z ξ n y-peakNormalizedU Z ξ n 0-
        (1/(2*Real.pi))*(∫z in ball (0:Plane) ((R/2)/peakScale Z ξ n),
          (Real.log ‖z‖-Real.log ‖y-z‖)*RadialPower.powerSource (p n) (peakNormalizedV Z ξ n z))|≤C ∧
      |peakNormalizedV Z ξ n y-peakNormalizedV Z ξ n 0-
        (1/(2*Real.pi))*(∫z in ball (0:Plane) ((R/2)/peakScale Z ξ n),
          (Real.log ‖z‖-Real.log ‖y-z‖)*RadialPower.powerSource (q n) (peakNormalizedU Z ξ n z))|≤C := by
  obtain ⟨C,hC,hgreen⟩ := normalized_centered_potential_bound D hg (isCompact_closedBall (a:Plane) R) hball
  obtain ⟨M,hM,hmass⟩ := actual_normalized_total_source_budget D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hloc := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax).1
  have hc := center_ball_eventually_inside hloc hR
  refine ⟨C*M,by positivity,?_⟩
  filter_upwards [hmass,hc] with n hm hn y hy
  have hAp : 0<peakA Z ξ n := (hscale.2 n).1
  have hδp : 0<peakScale Z ξ n := (hscale.2 n).2.1
  have hBp : 0<peakB Z ξ n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hb : ball (ξ n) (2*(R/4))⊆D.region := by
    rw [show 2*(R/4)=R/2 by ring]
    exact ball_subset_closedBall.trans (hn.trans hball)
  have hx : ξ n+peakScale Z ξ n • y∈closedBall (a:Plane) R := by
    apply hn
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδp]
    have hh := (le_div_iff₀ hδp).mp hy
    nlinarith
  have hgpair := solution_green_identity D hg (hp n) (hq n) (Z n)
  have hu := hgreen (hp n) (hq n) hδp hAp hBp (hscale.2 n).2.2.1
    (Z n).v (Z n).u (Z n).continuous_v (fun z hz=>((Z n).positive_v z hz).le)
    hgpair.1 (ξ n) (hξ n) (R/4) (by positivity) hb y hy hx
  have hv := hgreen (hq n) (hp n) hδp hBp hAp (hscale.2 n).2.2.2
    (Z n).u (Z n).v (Z n).continuous_u (fun z hz=>((Z n).positive_u z hz).le)
    hgpair.2 (ξ n) (hξ n) (R/4) (by positivity) hb y hy hx
  rw [show 2*(R/4)=R/2 by ring] at hu hv
  have heU : peakNormalizedU Z ξ n y-peakNormalizedU Z ξ n 0=
      q n*((Z n).u (ξ n+peakScale Z ξ n • y)/peakA Z ξ n-(Z n).u (ξ n)/peakA Z ξ n) := by
    simp only [peakNormalizedU,smul_zero,add_zero]
    ring
  have heV : peakNormalizedV Z ξ n y-peakNormalizedV Z ξ n 0=
      p n*((Z n).v (ξ n+peakScale Z ξ n • y)/peakB Z ξ n-(Z n).v (ξ n)/peakB Z ξ n) := by
    simp only [peakNormalizedV,smul_zero,add_zero]
    ring
  rw [heU,heV]
  exact ⟨hu.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm.1 hC.le),
    hv.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm.2 hC.le)⟩

end PlanarArxiv.Multicore
