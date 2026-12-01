import RadialEntireMassSymmetry
import RadialEntireMassZero
import RadialEntireIntervalGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
noncomputable section

namespace RadialShooting

/-- The decreasing V-density is dominated by the actual finite-mass zero
solution for every nonnegative shooting parameter, including endpoints. -/
theorem solution_family_v_integrable_nonneg (family : ∀ s, Solution s)
    {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun r => r*Real.exp ((family s).v r)) (Ioi 0) := by
  apply (solution_zero_finite_mass (family 0)).2.mono'
    (((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (family s).equation_v.continuous)).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖r*Real.exp ((family s).v r)‖ ≤ r*Real.exp ((family 0).v r)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (solution_family_order_le family hs hr.le).2) hr.le

/-- Dominated convergence proves actual continuity of the finite V-mass
through every positive parameter, without assuming both masses are finite. -/
theorem solution_family_v_mass_continuousAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun t => ∫ r in Ioi 0,r*Real.exp ((family t).v r)) s := by
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun r => r*Real.exp ((family 0).v r))
  · apply Filter.Eventually.of_forall
    intro t
    exact ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (family t).equation_v.continuous)).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
  · filter_upwards [Ici_mem_nhds hs] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (solution_family_order_le family ht hr.le).2) hr.le
  · exact (solution_zero_finite_mass (family 0)).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (continuous_const.mul (Real.continuous_exp.comp
      (solution_family_continuous family hr.le).2)).continuousAt

/-- A finite V-mass strictly above two forces U-integrability, because an
actual finite-radius flux already crosses the power-tail threshold. -/
theorem Solution.u_integrable_of_v_mass_gt_two {s : ℝ} (sol : Solution s)
    (hiV : IntegrableOn (fun r => r*Real.exp (sol.v r)) (Ioi 0))
    (ha : 2 < ∫ r in Ioi 0,r*Real.exp (sol.v r)) :
    IntegrableOn (fun r => r*Real.exp (sol.u r)) (Ioi 0) := by
  have hlim : Tendsto (radialMass (fun r => Real.exp (sol.v r))) atTop
      (𝓝 (∫ r in Ioi 0,r*Real.exp (sol.v r))) := by
    change Tendsto (fun R => ∫ r in 0..R,r*Real.exp (sol.v r)) atTop _
    simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi 0 hiV tendsto_id
  obtain ⟨R,hR,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (eventually_gt_nhds ha))).exists
  have hflux := sol.negative_equation_u.flux hR.le
  rw [←hflux] at hm
  simpa only [neg_neg] using sol.negative_equation_u.exp_neg_integrable_of_flux
    (fun r _ => (Real.exp_pos _).le) hR hm

/-- At a positive boundary of the finite-mass interval, the finite mass is
exactly two and its companion is infinite. The lower bound is obtained
from proved mass continuity and the actual interior Pohozaev identity. -/
theorem solution_family_right_endpoint (family : ∀ s, Solution s)
    {S : ℝ} (hS : 0 < S) (hJ : finiteMassParameters family = Ioo (-S) S) :
    extendedRadialMass (family S).v = 2 ∧ extendedRadialMass (family S).u = ∞ := by
  have hiV := solution_family_v_integrable_nonneg family hS.le
  have hnotfin : ¬ FiniteMass (family S) := by
    intro hf
    have hmem : S ∈ finiteMassParameters family := hf
    rw [hJ] at hmem
    exact (lt_irrefl S) hmem.2
  have hnotU : ¬ IntegrableOn (fun r => r*Real.exp ((family S).u r)) (Ioi 0) :=
    fun hiU => hnotfin ⟨hiU,hiV⟩
  have ha_le : (∫ r in Ioi 0,r*Real.exp ((family S).v r)) ≤ 2 := by
    by_contra h
    exact hnotU ((family S).u_integrable_of_v_mass_gt_two hiV (lt_of_not_ge h))
  have ha_ge : 2 ≤ ∫ r in Ioi 0,r*Real.exp ((family S).v r) := by
    have hlim := (solution_family_v_mass_continuousAt family hS).mono_left
      (show 𝓝[<] S ≤ 𝓝 S from inf_le_left)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hS)] with s hslt hspos
    have hmem : s ∈ finiteMassParameters family := by
      rw [hJ]
      have hsp : 0 < s := hspos
      exact ⟨by linarith,hslt⟩
    exact ((family s).finite_mass_identity hmem.1 hmem.2).1.le
  constructor
  · rw [extended_radial_mass_eq_integral hiV,le_antisymm ha_le ha_ge]
    norm_num
  · by_contra h
    exact hnotU ((extended_radial_mass_ne_top_iff (family S).equation_u.continuous).mp h)

/-- All four endpoint masses of manuscript Proposition 2.4, represented by
extended nonnegative integrals so infinite mass has its literal value. -/
theorem solution_family_endpoint_masses (family : ∀ s, Solution s)
    {S : ℝ} (hS : 0 < S) (hJ : finiteMassParameters family = Ioo (-S) S) :
    extendedRadialMass (family S).v = 2 ∧ extendedRadialMass (family S).u = ∞ ∧
    extendedRadialMass (family (-S)).v = ∞ ∧ extendedRadialMass (family (-S)).u = 2 := by
  have hp := solution_family_right_endpoint family hS hJ
  have hs := solution_family_extended_mass_swap family S
  exact ⟨hp.1,hp.2,hs.1.trans hp.2,hs.2.trans hp.1⟩

/-- The endpoint masses for the actual supremum endpoint. The interval
shape and endpoint positivity are supplied by proved shooting geometry. -/
theorem shooting_endpoint_masses (family : ∀ s, Solution s) :
    extendedRadialMass (family (shootingEndpoint family)).v = 2 ∧
    extendedRadialMass (family (shootingEndpoint family)).u = ∞ ∧
    extendedRadialMass (family (-shootingEndpoint family)).v = ∞ ∧
    extendedRadialMass (family (-shootingEndpoint family)).u = 2 :=
  solution_family_endpoint_masses family (finite_mass_parameters_interval family).1
    (finite_mass_parameters_interval family).2

end RadialShooting

#print axioms RadialShooting.solution_family_v_integrable_nonneg
#print axioms RadialShooting.solution_family_v_mass_continuousAt
#print axioms RadialShooting.Solution.u_integrable_of_v_mass_gt_two
#print axioms RadialShooting.solution_family_right_endpoint
#print axioms RadialShooting.solution_family_endpoint_masses
#print axioms RadialShooting.shooting_endpoint_masses
