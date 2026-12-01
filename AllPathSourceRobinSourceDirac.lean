import AllPathSourceRobinUpperBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth CommonConcentration NormalizedBoundary

/-- A transparent intermediate transfer: genuine energy Dirac convergence
and a source mass lower bound imply source Dirac convergence. The local
Holder inequality and both probability normalizations are proved internally.
The lower mass bound is explicitly retained for the later Pohozaev supply. -/
theorem source_dirac_of_energy_dirac_and_mass_bounds (D : Domain)
    (w : ℕ → Plane → ℝ)
    (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b : ℕ → ℝ) (hb : ∀ n, 2 ≤ b n) (hbt : Tendsto b atTop atTop)
    (a : closure D.region)
    (hweak : Tendsto (fun n => domainPowerClosureProbability D (w n) (hw n)
      (hpos n) (b n+1) (by linarith [hb n])) atTop (𝓝 (diracProba a)))
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hlower : ∀ᶠ n in atTop,
      c*(∫ x in D.region,(w n x)^(b n+1)) ≤ ∫ x in D.region,(w n x)^(b n))
    (hupper : ∀ᶠ n in atTop,
      (max (volume.real D.region) 1)^(1/(b n+1))*
        (∫ x in D.region,(w n x)^(b n+1))^(b n/(b n+1)) ≤
      K*(∫ x in D.region,(w n x)^(b n+1))) :
    Tendsto (fun n => domainPowerClosureProbability D (w n) (hw n)
      (hpos n) (b n) (by linarith [hb n])) atTop (𝓝 (diracProba a)) := by
  let E := fun n => ∫ x in D.region,(w n x)^(b n+1)
  let α := fun n => ∫ x in D.region,(w n x)^(b n)
  let μ := fun n => domainPowerClosureProbability D (w n) (hw n)
    (hpos n) (b n+1) (by linarith [hb n])
  let ν := fun n => domainPowerClosureProbability D (w n) (hw n)
    (hpos n) (b n) (by linarith [hb n])
  have hE (n : ℕ) : 0 < E n :=
    positive_domain_power_integral D (by linarith [hb n]) (hw n) (hpos n)
  have hα (n : ℕ) : 0 < α n :=
    positive_domain_power_integral D (by linarith [hb n]) (hw n) (hpos n)
  have hext : Tendsto (fun n => b n/(b n+1)) atTop (𝓝 1) := by
    have hi : Tendsto (fun n => 1/(b n+1)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using
        tendsto_inv_atTop_zero.comp (hbt.atTop_add tendsto_const_nhds)
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hi
    simp only [sub_zero] at ht
    convert! ht using 1
    ext n
    have hn : b n+1 ≠ 0 := by linarith [hb n]
    field_simp
    ring
  apply probability_tendsto_dirac_of_real_compl_ball ν a
  intro ρ hρ
  let m := fun n => (μ n : Measure (closure D.region)).real (ball a ρ)ᶜ
  have hm : Tendsto m atTop (𝓝 0) := probability_real_compl_ball_tendsto_zero hweak hρ
  have hmroot : Tendsto (fun n => (m n)^(b n/(b n+1))) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow one_ne_zero] using hm.rpow hext (Or.inr zero_lt_one)
  have hmajor : Tendsto (fun n => (K/c)*(m n)^(b n/(b n+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmroot.const_mul (K/c)
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hmajor
  filter_upwards [hlower,hupper] with n hnlow hnup
  have hl := domain_power_source_tail_holder D (hw n) (hpos n) (by linarith [hb n] : 0 < b n)
    (A := D.region \ ball (a : Plane) ρ)
    (D.isOpen.measurableSet.diff measurableSet_ball) sdiff_subset
  have hm_eq := domain_power_closure_probability_real_compl_ball D (hw n) (hpos n)
    (by linarith [hb n] : 0 < b n+1) a ρ
  have hn_eq := domain_power_closure_probability_real_compl_ball D (hw n) (hpos n)
    (by linarith [hb n] : 0 < b n) a ρ
  have hm_eq' : m n = (∫ x in D.region \ ball (a : Plane) ρ,(w n x)^(b n+1))/E n := hm_eq
  have hcoef : ((max (volume.real D.region) 1)^(1/(b n+1))*(E n)^(b n/(b n+1)))/(α n) ≤ K/c := by
    apply (div_le_iff₀ (hα n)).mpr
    have hEα : E n ≤ α n/c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hnlow)
    calc
      _ ≤ K*E n := hnup
      _ ≤ K*(α n/c) := mul_le_mul_of_nonneg_left hEα hK.le
      _ = _ := by ring
  have hl' : (ν n : Measure (closure D.region)).real (ball a ρ)ᶜ ≤
      (((max (volume.real D.region) 1)^(1/(b n+1))*(E n)^(b n/(b n+1)))/(α n))*
        (m n)^(b n/(b n+1)) := by
    rw [hn_eq,hm_eq']
    exact hl
  exact hl'.trans (mul_le_mul_of_nonneg_right hcoef
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))

end PlanarPDE.AllPathSourceRobin
