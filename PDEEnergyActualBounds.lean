import PDEEnergyKernelInterface
import PDEEnergyMaximumCalculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.EnergyGrowth
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem continuous_domain_data (D : Domain) {f : Plane → ℝ}
    (hc : ContinuousOn f (closure D.region))
    (hpos : ∀ x ∈ D.region, 0 < f x) :
    AEStronglyMeasurable f (volume.restrict D.region) ∧
    (0 ≤ᵐ[volume.restrict D.region] f) ∧
    (∀ᵐ x ∂volume.restrict D.region, f x ≤ peak D f) := by
  refine ⟨(hc.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet,?_,?_⟩
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (hpos x hx).le
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D hc (subset_closure hx)

theorem positive_domain_power_integral (D : Domain) {f : Plane → ℝ} {q : ℝ}
    (hq : 0 < q) (hc : ContinuousOn f (closure D.region))
    (hpos : ∀ x ∈ D.region, 0 < f x) :
    0 < ∫ x in D.region, f x^q := by
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨hf,hf0,hfL⟩ := continuous_domain_data D hc hpos
  have hi : IntegrableOn (fun x => f x^q) D.region :=
    (bounded_power_source_memLp hf hf0 hfL hq.le 1).integrable le_rfl
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (hf0.mono fun x hx => Real.rpow_nonneg hx q) hi).mpr
  have he : Function.support (fun x => f x^q) ∩ D.region = D.region := by
    apply inter_eq_right.mpr
    intro x hx
    exact (Real.rpow_pos_of_pos (hpos x hx) q).ne'
  rw [he]
  exact D.isOpen.measure_pos volume D.nonempty

/-- Uniform peak estimates for the original positive classical PDE, with
actual nonlinear energy bounds. All kernel, mass, and entropy estimates
are proved internally and the constant precedes the exponents/solution. -/
theorem actual_energy_maximum_growth (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {E0 : ℝ} (hE0 : 0 < E0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p q : ℝ} (s : Solution D p q),
      2 ≤ p → p ≤ q →
      (∫ x in D.region, (s.u x)^(q+1)) ≤ E0/p →
      (∫ x in D.region, (s.v x)^(p+1)) ≤ E0/p →
      peak D s.u ≤ C ∧
        peak D s.v ≤ C*(1+Real.log ((q+1)/(p+1))/p) := by
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨R,hR,hdiam,hpotential⟩ := actual_solution_raw_potential_bound D hg
  obtain ⟨CK,hCK,hkernel⟩ := logarithmic_kernel_holder_data hR
  let A := max ((volume.restrict D.region).real univ) 1 * max E0 1 * Real.exp 1
  have hA : 0 < A := by dsimp [A]; positivity
  let Cpot := CK/(2*Real.pi)
  have hCpot : 0 < Cpot := by dsimp [Cpot]; positivity
  let CM := CK*(2*max E0 1*Real.exp 1)/(2*Real.pi)
  obtain ⟨CN,hCN,hgrowth⟩ := maximum_growth_scalar
    (by positivity : 0 ≤ Cpot*Real.exp 1*A)
    (by positivity : 0 ≤ Cpot*Real.exp 1*(A+1))
  let C := max 1 (max CM CN)
  refine ⟨C,le_max_left _ _,?_⟩
  intro p q s hp hpq hEu hEv
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  obtain ⟨hu,hu0,huM⟩ := continuous_domain_data D s.continuous_u s.positive_u
  obtain ⟨hv,hv0,hvN⟩ := continuous_domain_data D s.continuous_v s.positive_v
  have hM : 0 < peak D s.u := peak_pos D s.continuous_u s.positive_u
  have hN : 0 < peak D s.v := peak_pos D s.continuous_v s.positive_v
  have hsub (x : Plane) (hx : x ∈ closure D.region) : D.region ⊆ ball x R := by
    intro y hy
    simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hdiam x hx y (subset_closure hy)
  have hMbound : peak D s.u ≤ CM := by
    obtain ⟨x,hx,hxe,_⟩ := peak_attained D s.continuous_u
    obtain ⟨hg0,hgLp,hgC⟩ := hkernel D.region x (p+1) (by linarith)
      D.isOpen.measurableSet (hsub x hx)
    have hh := source_potential_energy_budget hp hE0 hCK.le hv hv0 hvN hEv hg0 hgLp hgC
    have hpot := (hpotential hp1 hq1 s x hx).1
    rw [hxe] at hpot
    exact hpot.trans (div_le_div_of_nonneg_right hh (by positivity))
  let m := ∫ x in D.region, (s.u x)^q
  have hm : 0 < m := positive_domain_power_integral D hq0 s.continuous_u s.positive_u
  have hmA : m ≤ A/p := source_mass_energy_budget hp hpq hE0 hu hu0 huM hEu
  have hNlog : peak D s.v ≤ (Cpot*Real.exp 1*A)*(q/p)*max (Real.log (peak D s.u)) 0+
      Cpot*Real.exp 1*(A+1) := by
    obtain ⟨x,hx,hxe,_⟩ := peak_attained D s.continuous_v
    have hsrc : AEStronglyMeasurable (fun y => (s.u y)^q) (volume.restrict D.region) :=
      (hu.aemeasurable.pow_const q).aestronglyMeasurable
    have hsrc0 : 0 ≤ᵐ[volume.restrict D.region] fun y => (s.u y)^q :=
      hu0.mono fun y hy => Real.rpow_nonneg hy q
    have hsrcL : ∀ᵐ y ∂volume.restrict D.region, (s.u y)^q ≤ (peak D s.u)^q := by
      filter_upwards [hu0,huM] with y hy0 hyM
      exact Real.rpow_le_rpow hy0 hyM hq0.le
    have hg0 := (hkernel D.region x 2 (by norm_num) D.isOpen.measurableSet (hsub x hx)).1
    have hh := logarithmic_potential_mass_height hm (Real.rpow_pos_of_pos hM q) hCK.le
      hsrc hsrc0 hsrcL rfl hg0 (fun t ht =>
        (hkernel D.region x t ht D.isOpen.measurableSet (hsub x hx)).2)
    have hpot := (hpotential hp1 hq1 s x hx).2
    rw [hxe] at hpot
    have hlogpot : peak D s.v ≤ Cpot*Real.exp 1*m*
        (2+max (Real.log ((peak D s.u)^q)) 0+max (Real.log (1/m)) 0) := by
      apply hpot.trans
      calc
        _ ≤ _ := div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 2*Real.pi)
        _ = _ := by dsimp [Cpot]; ring
    exact potential_to_peak_log_budget hM hm hp hq0.le hA.le hCpot.le hmA hlogpot
  have hNbound := hgrowth p q (peak D s.u) (peak D s.v) hp hpq hN
    (s.pde_log_balance_ordered hp1 hpq).2 hNlog
  have hfactor : 0 ≤ 1+Real.log ((q+1)/(p+1))/p := by
    have hl := Real.log_nonneg ((one_le_div (by linarith : 0 < p+1)).mpr (by linarith : p+1 ≤ q+1))
    positivity
  exact ⟨hMbound.trans ((le_max_left CM CN).trans (le_max_right 1 _)),
    hNbound.trans (mul_le_mul_of_nonneg_right
      ((le_max_right CM CN).trans (le_max_right 1 _)) hfactor)⟩

end PlanarPDE.EnergyGrowth
