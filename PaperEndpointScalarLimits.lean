import PaperCorollary29
import GeneralEndpointSourceScalar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- The endpoint scale conversion on the full original sequence. The
positive-exponent restriction needed for the algebra is only eventual. -/
theorem endpoint_scale_tendsto (p q E : ℕ → ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (hratio : Tendsto (fun n => q n/p n) atTop atTop) {C : ℝ}
    (hE : Tendsto (fun n => P (p n) (q n)*E n) atTop (𝓝 C)) :
    Tendsto (fun n => p n*E n) atTop (𝓝 (C/2)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hpt.eventually_gt_atTop 0).and (hqt.eventually_gt_atTop 0))
  have ht : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    (show StrictMono (fun n : ℕ => n+N) from fun _ _ h => Nat.add_lt_add_right h N).tendsto_atTop
  have hh := PlanarPDE.GeneralEndpointSource.endpoint_energy_scale
    (p := fun n => p (n+N)) (q := fun n => q (n+N)) (E := fun n => E (n+N))
    (fun n => (hN (n+N) (by omega)).1) (fun n => (hN (n+N) (by omega)).2)
    (hratio.comp ht) (hE.comp ht)
  exact (tendsto_add_atTop_iff_nat N).mp hh

/-- The full-sequence first source mass and energy limits give the lower
limit of the larger physical peak, with the actual domain energy identity. -/
theorem endpoint_large_peak_liminf (D : Domain)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hE : Tendsto (fun n => p n*solutionEnergy (Z n)) atTop (𝓝 (4*Real.pi*Real.exp 1)))
    (hα : Tendsto (fun n => p n*(∫ x in D.region, ((Z n).v x)^(p n)))
      atTop (𝓝 (4*Real.pi))) :
    ((Real.exp 1 : ℝ) : EReal) ≤
      liminf (fun n => ((peak D (Z n).v : ℝ) : EReal)) atTop := by
  have ht : Tendsto (fun n => solutionEnergy (Z n)/(∫ x in D.region, ((Z n).v x)^(p n)))
      atTop (𝓝 (Real.exp 1)) := by
    have hh := hE.div hα (by positivity : 4*Real.pi ≠ 0)
    have he : 4*Real.pi*Real.exp 1/(4*Real.pi)=Real.exp 1 := by
      field_simp
    rw [he] at hh
    apply hh.congr'
    filter_upwards [hpt.eventually_gt_atTop 0] with n hn
    exact mul_div_mul_left _ _ hn.ne'
  have hbase := EReal.tendsto_coe.mpr ht
  rw [←hbase.liminf_eq]
  have he : ∀ᶠ n in atTop,
      ((solutionEnergy (Z n)/(∫ x in D.region, ((Z n).v x)^(p n)) : ℝ) : EReal) ≤
        ((peak D (Z n).v : ℝ) : EReal) := by
    filter_upwards [hpt.eventually_gt_atTop 1,hqt.eventually_gt_atTop 1] with n hn hm
    have hEeq := (LevelTest.solution_energy D hn hm (Z n)).2.1
    change solutionEnergy (Z n)=(∫ x in D.region, ((Z n).v x)^(p n+1)) at hEeq
    have hb := PlanarPDE.AllPathSourceRobin.domain_power_energy_le_peak_mass D
      (Z n).continuous_v (Z n).positive_v (by linarith : 0 ≤ p n)
    rw [←hEeq] at hb
    have hapos := domain_positive_power_integral_pos D (Z n).continuous_v (Z n).positive_v
      (by linarith : 0 < p n)
    exact_mod_cast (div_le_iff₀ hapos).mpr hb
  exact liminf_le_liminf he

end PlanarArxiv.Concentration
