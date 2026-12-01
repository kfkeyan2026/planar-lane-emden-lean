import DiskPrescribedHeightExistence
import DiskAllPathMassEndpoints

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.DiskPrescribedHeight
open DiskAllPath

/-- Every actual exact-height selection with q>=p escapes every compact
ratio interval. The proof uses uniform compact-ratio error directly; no
subsequence, continuity of the selection, or endpoint height law is assumed. -/
theorem actual_exact_height_ratio_tendsto {H : ℝ} (hH : Real.exp 1 ≤ H)
    (p q : ℕ→ℝ) (hp : Tendsto p atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n))
    (horder : ∀ᶠn in atTop,p n ≤ q n)
    (hheight : ∀ᶠn in atTop,(S n).v 0=H) :
    Tendsto (fun n=>q n/p n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  let B := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  have hd : 0<1+B := by linarith
  have hfrac : B/(1+B)<1 := (div_lt_one hd).mpr (by linarith)
  have hgap : 0<Real.exp 1-Real.exp (B/(1+B)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr hfrac)
  obtain ⟨P,hP,hclose⟩ := actual_compact_ratio_second_peak zero_lt_one hB (half_pos hgap)
  filter_upwards [hp.eventually_ge_atTop P,horder,hheight] with n hpn hqn hN
  have hp0 : 0<p n := hP.trans_le hpn
  have hk1 : 1 ≤ q n/p n := (one_le_div hp0).mpr hqn
  have hnB : B<q n/p n := by
    by_contra hn
    have hkB := le_of_not_gt hn
    have hh := hclose (p n) (q n) hpn ⟨hk1,hkB⟩ (S n)
    rw [hN] at hh
    have hden : 0<1+q n/p n := by linarith
    have hfracB : (q n/p n)/(1+q n/p n) ≤ B/(1+B) := by
      apply (div_le_div_iff₀ hden hd).mpr
      nlinarith
    have he := Real.exp_le_exp.mpr hfracB
    have hv := (le_abs_self (H-Real.exp ((q n/p n)/(1+q n/p n)))).trans hh
    linarith
  exact (le_max_left M 1).trans hnB.le

/-- The first actual peak of every exact-height selection tends to one.
All source/energy/concentration hypotheses of the endpoint theorem are
supplied by the actual disk results on this same original path. -/
theorem actual_exact_height_first_peak {H : ℝ} (hH : Real.exp 1 ≤ H)
    (p q : ℕ→ℝ) (hp : Tendsto p atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n))
    (horder : ∀ᶠn in atTop,p n ≤ q n)
    (hheight : ∀ᶠn in atTop,(S n).v 0=H) :
    Tendsto (fun n=>(S n).u 0) atTop (𝓝 1) := by
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono' atTop horder hp
  have hr := actual_exact_height_ratio_tendsto hH p q hp S horder hheight
  have hc := GeneralEndpointSource.original_general_domain_endpoint_source_coefficients
    unitDisk disk_C4_graph p q hp hq S (actual_disk_energy_limit p q hp hq S)
    diskOrigin (actual_disk_energy_concentration_germ p q hp hq S)
    (by change dist (0:Plane) 0 < 1; simp) hr
  apply hc.small_peak.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 1),hq.eventually (eventually_gt_atTop 1)] with n hpn hqn
  have hrad := DiskAllPositive.actual_disk_radial (S n) hpn hqn
  exact (S n).disk_peak_at_center_u hrad.1 hrad.2

end PlanarPDE.DiskPrescribedHeight
