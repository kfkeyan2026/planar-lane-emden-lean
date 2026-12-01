import PDEEnergySequenceCalculus
import PDEEnergyMaximumCalculus
import LinearBarrierPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.EnergyGrowth

/-- The torsion function required for the endpoint lower bound is obtained
from the actual Dirichlet problem on the original domain. -/
theorem actual_torsion_exists (D : Domain)
    (hg : ∀ x ∈ frontier D.region,
      RadialPower.ProjectionBoundaryRegularity.ClassicalBridge.C4GraphBoundaryAt D.region x) :
    Nonempty (Torsion D) := by
  obtain ⟨w,C,hC,hw,_hP,hz,hLap,_hb⟩ :=
    RadialPower.LinearBarrier.exists_classical_torsion D.isOpen
      (D.compact.isBounded.subset subset_closure) hg
  refine ⟨⟨w,hw.continuousOn,?_,hz,hLap⟩⟩
  intro x hx
  exact hw.contDiffAt (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)

/-- The energy growth budget implies the endpoint peak limit even when
the other peak is unbounded. The lower estimate uses the actual torsion
solution and the upper estimate uses the actual PDE peak comparison. -/
theorem first_peak_tendsto_one_from_growth (D : Domain)
    (hg : ∀ x ∈ frontier D.region,
      RadialPower.ProjectionBoundaryRegularity.ClassicalBridge.C4GraphBoundaryAt D.region x)
    {p q : ℕ → ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n/p n) atTop atTop)
    {C : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ᶠ n in atTop,
      peak D (s n).v ≤ C*(1+Real.log ((q n+1)/(p n+1))/p n)) :
    Tendsto (fun n => peak D (s n).u) atTop (𝓝 1) := by
  obtain ⟨t⟩ := actual_torsion_exists D hg
  have hlower : Tendsto (fun n => (-(p n+1)/(p n*q n-1))*
      Real.log (uniformNorm D t.τ)) atTop (𝓝 0) := by
    simpa only [neg_div,neg_zero,zero_mul] using
      (torsion_exponent_tendsto_zero hp hq).neg.mul
        (tendsto_const_nhds (x := Real.log (uniformNorm D t.τ)))
  have hupper := logarithmic_ratio_upper_tendsto (shifted_ratio_atTop hp hr) C
  have hlog : Tendsto (fun n => Real.log (peak D (s n).u)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
      simpa only [(s n).uniformNorm_u] using (s n).endpoint_log_lower t hpn hqn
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

end PlanarPDE.EnergyGrowth
