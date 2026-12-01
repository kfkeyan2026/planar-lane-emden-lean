import DiskTorsion
import PDEEnergyPeakLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology ENNReal InnerProductSpace
namespace PlanarArxiv.Growth
open PlanarPDE PlanarPDE.EnergyGrowth

/-- The paraboloid over a containing ball controls both peaks, even when a
    boundary value problem for the torsion function has not been solved. -/
theorem peak_barrier (D : Domain) : ∃ T : ℝ, 0 < T ∧
    ∀ {p q : ℝ} (s : Solution D p q), 0 ≤ p →
      peak D s.u ≤ T * (peak D s.v)^p := by
  obtain ⟨R,hR,hball⟩ := D.compact.isBounded.subset_ball_lt 0 (0 : Plane)
  let b : Plane → ℝ := fun x => (R^2-‖x‖^2)/4
  have hb : ContDiff ℝ 2 b := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 4
  have hbΔ (x : Plane) : -Laplacian.laplacian b x = 1 := by
    have heq : b = (fun _ : Plane => R^2/4) - (1/4:ℝ) • (fun x : Plane => ‖x‖^2) := by
      ext y
      simp only [b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hsm : ContDiffAt ℝ 2 ((1/4:ℝ) • (fun x : Plane => ‖x‖^2)) x :=
      (contDiff_norm_sq ℝ).contDiffAt.const_smul (1/4:ℝ)
    rw [heq,ContDiffAt.laplacian_sub contDiffAt_const hsm,
      laplacian_const,laplacian_smul (1/4:ℝ) (contDiff_norm_sq ℝ).contDiffAt,
      RadialLaplacian.laplacian_norm_sq_plane]
    norm_num
  refine ⟨R^2/4,by positivity,?_⟩
  intro p q s hp
  let C := (peak D s.v)^p
  have hC : 0 ≤ C := Real.rpow_nonneg (peak_pos D s.continuous_v s.positive_v).le _
  have hs (x : Plane) (hx : x ∈ D.region) : -Laplacian.laplacian s.u x ≤ C := by
    rw [s.equation_u x hx]
    exact Real.rpow_le_rpow (s.positive_v x hx).le (le_peak D s.continuous_v (subset_closure hx)) hp
  have hh := le_of_laplacian_nonneg_of_le_frontier
    (f := s.u - C • b) (s := D.region) (C := 0)
    D.compact (s.continuous_u.sub (hb.continuous.continuousOn.const_smul C)).upperSemicontinuousOn
    (fun x hx=>(s.smooth_u x (D.isOpen.interior_eq ▸ hx)).sub (hb.contDiffAt.const_smul C))
    (by
      intro x hx
      have hx' : x∈D.region := D.isOpen.interior_eq ▸ hx
      have hsm : ContDiffAt ℝ 2 (C • b) x := hb.contDiffAt.const_smul C
      rw [(s.smooth_u x hx').laplacian_sub hsm,
        laplacian_smul C hb.contDiffAt]
      have ht : Laplacian.laplacian b x = -1 := by linarith [hbΔ x]
      rw [ht]
      simpa only [smul_eq_mul,mul_neg_one,sub_neg_eq_add] using (by linarith [hs x hx'] : 0 ≤ Laplacian.laplacian s.u x + C))
    (by
      intro x hx
      have hn : ‖x‖ < R := by simpa only [mem_ball,dist_zero_right] using hball (frontier_subset_closure hx)
      have hnn : 0 ≤ b x := by dsimp [b]; nlinarith [norm_nonneg x,sq_nonneg (R-‖x‖),mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg hR.le (norm_nonneg x))]
      simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,s.boundary_u x hx,zero_sub,neg_nonpos] using (mul_nonneg hC hnn))
  obtain ⟨x,hx,he,_⟩ := peak_attained D s.continuous_u
  rw [←he]
  have h := hh x hx
  change s.u x - C * b x ≤ 0 at h
  calc
    _ ≤ C * b x := sub_nonpos.mp h
    _ ≤ C * (R^2/4) := mul_le_mul_of_nonneg_left (by dsimp [b]; linarith [sq_nonneg ‖x‖]) hC
    _ = _ := mul_comm _ _

/-- Endpoint peak limit for the cross-energy growth estimate. -/
theorem peak_limit (D : Domain)
    {p q : ℕ → ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n/p n) atTop atTop)
    {C : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ᶠ n in atTop,
      peak D (s n).v ≤ C*(1+Real.log ((q n+1)/(p n+1))/p n)) :
    Tendsto (fun n => peak D (s n).u) atTop (𝓝 1) := by
  obtain ⟨T,hT,hpeak⟩ := peak_barrier D
  have hlower : Tendsto (fun n => (-(p n+1)/(p n*q n-1))*
      Real.log T) atTop (𝓝 0) := by
    simpa only [neg_div,neg_zero,zero_mul] using
      (torsion_exponent_tendsto_zero hp hq).neg.mul
        (tendsto_const_nhds (x := Real.log T))
  have hupper := logarithmic_ratio_upper_tendsto (shifted_ratio_atTop hp hr) C
  have hlog : Tendsto (fun n => Real.log (peak D (s n).u)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
      have hu := peak_pos D (s n).continuous_u (s n).positive_u
      have hv := peak_pos D (s n).continuous_v (s n).positive_v
      have h := torsion_lower_of_coupled_bounds hu hv hT hpn hqn
        (hpeak (s n) (by linarith)) (hpeak (s n).exchange (by linarith))
      simpa only [Real.log_rpow hT] using Real.log_le_log (Real.rpow_pos_of_pos hT _) h
    · filter_upwards [hp.eventually_ge_atTop 2,hr.eventually_ge_atTop 1,hbound]
        with n hpn hrn hbn
      have hp0 : 0 < p n := by linarith
      have hpq : p n ≤ q n := (one_le_div hp0).mp hrn
      exact first_peak_log_upper_from_growth hpn hpq
        (peak_pos D (s n).continuous_v (s n).positive_v) hC
        ((s n).pde_log_balance_ordered (by linarith) hpq).2 hbn
  have he := Real.continuous_exp.continuousAt.tendsto.comp hlog
  simp only [Real.exp_zero] at he
  apply he.congr
  intro n
  exact Real.exp_log (peak_pos D (s n).continuous_u (s n).positive_u)
end PlanarArxiv.Growth
