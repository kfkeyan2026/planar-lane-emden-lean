import RadialEntireMassOpen
import RadialShootingActualVariation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
noncomputable section

namespace RadialShooting

lemma RegularEquation.dilate_sub {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    RegularEquation (fun r => w (a*r)-c) (fun r => a*dw (a*r))
      (fun r => a^2*f (a*r)) := by
  have hm : MapsTo (fun r : ℝ => a*r) (Ici 0) (Ici 0) :=
    fun r hr => mul_nonneg ha.le hr
  have hc : ContinuousOn (fun r : ℝ => a*r) (Ici 0) :=
    continuousOn_const.mul continuousOn_id
  refine ⟨(h.continuous.comp hc hm).sub continuousOn_const,
    continuousOn_const.mul (h.continuous_slope.comp hc hm),
    continuousOn_const.mul (h.continuous_source.comp hc hm), ?_, ?_⟩
  · intro r hr
    convert! ((h.derivative (a*r) (mul_nonneg ha.le hr)).comp r
      ((hasDerivAt_id r).const_mul a)).sub_const c using 1
    simp [mul_comm]
  · intro r hr
    convert! ((h.equation (a*r) (mul_pos ha hr)).comp r
      ((hasDerivAt_id r).const_mul a)).const_mul a using 1
    simp only [mul_one]
    field_simp

lemma shooting_scale_square (s : ℝ) : (Real.exp (-s/2))^2 = Real.exp (-s) := by
  rw [pow_two, ←Real.exp_add]
  congr 1
  ring

/-- Exact interchange-and-scaling symmetry, constructed from the genuine
radial equations and central data of a solution. -/
def Solution.swapScale {s : ℝ} (sol : Solution s) : Solution (-s) := by
  let a := Real.exp (-s/2)
  have ha : 0 < a := Real.exp_pos _
  have hsource (x : ℝ) : a^2*(-Real.exp x) = -Real.exp (x-s) := by
    dsimp [a]
    rw [shooting_scale_square,sub_eq_add_neg,Real.exp_add]
    ring
  refine { u := fun r => sol.v (a*r)-s
           v := fun r => sol.u (a*r)-s
           du := fun r => a*sol.dv (a*r)
           dv := fun r => a*sol.du (a*r)
           equation_u := ?_
           equation_v := ?_
           initial_u := ?_
           initial_v := ?_
           initial_du := ?_
           initial_dv := ?_ }
  · exact (sol.equation_v.dilate_sub ha s).congr_source (fun r _ => (hsource _).symm)
  · exact (sol.equation_u.dilate_sub ha s).congr_source (fun r _ => (hsource _).symm)
  · simp [sol.initial_v]
  · simp [sol.initial_u]
  · simp [sol.initial_dv]
  · simp [sol.initial_du]

/-- The manuscript's exact formula follows from actual IVP uniqueness. -/
theorem solution_family_swap (family : ∀ s, Solution s) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (family (-s)).u r = (family s).v (Real.exp (-s/2)*r)-s ∧
    (family (-s)).v r = (family s).u (Real.exp (-s/2)*r)-s :=
  solution_unique (family (-s)) (family s).swapScale r hr

lemma radial_exp_scaled (w : ℝ → ℝ) (s r : ℝ) :
    r*Real.exp (w (Real.exp (-s/2)*r)-s) =
      Real.exp (-s/2)*((Real.exp (-s/2)*r)*Real.exp (w (Real.exp (-s/2)*r))) := by
  rw [sub_eq_add_neg,Real.exp_add]
  rw [←shooting_scale_square s]
  ring

/-- Change of variables for each finite-radius mass, with no finite total
mass assumption. -/
theorem radial_mass_scaled (w : ℝ → ℝ) (s R : ℝ) :
    radialMass (fun r => Real.exp (w (Real.exp (-s/2)*r)-s)) R =
      radialMass (fun r => Real.exp (w r)) (Real.exp (-s/2)*R) := by
  simp only [radialMass,radial_exp_scaled]
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul,mul_zero] using
    intervalIntegral.smul_integral_comp_mul_left
      (f := fun r => r*Real.exp (w r)) (a := (0:ℝ)) (b := R) (Real.exp (-s/2))

/-- Genuine improper integral change of variables. Integrability is handled
separately below, so this identity never asserts finiteness by itself. -/
theorem total_mass_scaled (w : ℝ → ℝ) (s : ℝ) :
    (∫ r in Ioi 0,r*Real.exp (w (Real.exp (-s/2)*r)-s)) =
      ∫ r in Ioi 0,r*Real.exp (w r) := by
  simp only [radial_exp_scaled]
  rw [integral_const_mul]
  simpa only [smul_eq_mul,mul_zero] using
    integral_comp_mul_left_Ioi' (fun r => r*Real.exp (w r)) 0 (Real.exp_pos (-s/2))

theorem integrable_mass_scaled_iff (w : ℝ → ℝ) (s : ℝ) :
    IntegrableOn (fun r => r*Real.exp (w (Real.exp (-s/2)*r)-s)) (Ioi 0) ↔
      IntegrableOn (fun r => r*Real.exp (w r)) (Ioi 0) := by
  simp only [radial_exp_scaled,IntegrableOn]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero (-s/2)))]
  simpa only [mul_zero,IntegrableOn] using
    integrableOn_Ioi_comp_mul_left_iff (fun r => r*Real.exp (w r)) 0 (Real.exp_pos (-s/2))

theorem solution_family_integrable_swap (family : ∀ s, Solution s) (s : ℝ) :
    (IntegrableOn (fun r => r*Real.exp ((family (-s)).u r)) (Ioi 0) ↔
      IntegrableOn (fun r => r*Real.exp ((family s).v r)) (Ioi 0)) ∧
    (IntegrableOn (fun r => r*Real.exp ((family (-s)).v r)) (Ioi 0) ↔
      IntegrableOn (fun r => r*Real.exp ((family s).u r)) (Ioi 0)) := by
  have hU : (fun r => r*Real.exp ((family (-s)).u r)) =ᵐ[volume.restrict (Ioi 0)]
      (fun r => r*Real.exp ((family s).v (Real.exp (-s/2)*r)-s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(solution_family_swap family s (le_of_lt hr)).1]
  have hV : (fun r => r*Real.exp ((family (-s)).v r)) =ᵐ[volume.restrict (Ioi 0)]
      (fun r => r*Real.exp ((family s).u (Real.exp (-s/2)*r)-s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(solution_family_swap family s (le_of_lt hr)).2]
  exact ⟨(integrable_congr hU).trans (integrable_mass_scaled_iff _ s),
    (integrable_congr hV).trans (integrable_mass_scaled_iff _ s)⟩

theorem finite_mass_parameters_symmetric (family : ∀ s, Solution s) (s : ℝ) :
    -s ∈ finiteMassParameters family ↔ s ∈ finiteMassParameters family := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [(solution_family_integrable_swap family s).1,
    (solution_family_integrable_swap family s).2]
  exact and_comm

theorem solution_family_radial_mass_swap (family : ∀ s, Solution s) (s : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    radialMass (fun r => Real.exp ((family (-s)).v r)) R =
      radialMass (fun r => Real.exp ((family s).u r)) (Real.exp (-s/2)*R) ∧
    radialMass (fun r => Real.exp ((family (-s)).u r)) R =
      radialMass (fun r => Real.exp ((family s).v r)) (Real.exp (-s/2)*R) := by
  constructor
  · rw [←radial_mass_scaled ((family s).u) s R]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only
    rw [(solution_family_swap family s hr.1).2]
  · rw [←radial_mass_scaled ((family s).v) s R]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only
    rw [(solution_family_swap family s hr.1).1]

theorem solution_family_total_mass_swap (family : ∀ s, Solution s) (s : ℝ) :
    (∫ r in Ioi 0,r*Real.exp ((family (-s)).v r)) =
      (∫ r in Ioi 0,r*Real.exp ((family s).u r)) ∧
    (∫ r in Ioi 0,r*Real.exp ((family (-s)).u r)) =
      ∫ r in Ioi 0,r*Real.exp ((family s).v r) := by
  constructor
  · rw [←total_mass_scaled ((family s).u) s]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(solution_family_swap family s (le_of_lt hr)).2]
  · rw [←total_mass_scaled ((family s).v) s]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(solution_family_swap family s (le_of_lt hr)).1]

/-- Nonnegative radial mass, preserving the value infinity for nonintegrable
sources. This is the mass notion used at the endpoint parameters. -/
def extendedRadialMass (w : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r*Real.exp (w r))

theorem extended_radial_mass_ne_top_iff {w : ℝ → ℝ}
    (hc : ContinuousOn w (Ici 0)) :
    extendedRadialMass w ≠ ∞ ↔ IntegrableOn (fun r => r*Real.exp (w r)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun r => r*Real.exp (w r))
      (volume.restrict (Ioi 0)) :=
    ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn hc)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun r => r*Real.exp (w r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (le_of_lt hr) (Real.exp_pos _).le
  exact MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas hn

theorem extended_radial_mass_eq_integral {w : ℝ → ℝ}
    (hi : IntegrableOn (fun r => r*Real.exp (w r)) (Ioi 0)) :
    extendedRadialMass w = ENNReal.ofReal (∫ r in Ioi 0,r*Real.exp (w r)) := by
  apply (ofReal_integral_eq_lintegral_ofReal hi _).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (le_of_lt hr) (Real.exp_pos _).le

lemma smul_map_positive_volume {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a • Measure.map (fun r : ℝ => a*r) (volume.restrict (Ioi 0)) =
      volume.restrict (Ioi 0) := by
  have hp : (fun r : ℝ => a*r) ⁻¹' Ioi 0 = Ioi 0 := by
    ext r
    simp only [mem_preimage,mem_Ioi,mul_pos_iff_of_pos_left ha]
  have he : Measure.map (fun r : ℝ => a*r) (volume.restrict (Ioi 0)) =
      (Measure.map (fun r : ℝ => a*r) volume).restrict (Ioi 0) := by
    rw [Measure.restrict_map (measurable_const_mul a) measurableSet_Ioi,hp]
  rw [he,←Measure.restrict_smul]
  simpa only [abs_of_pos ha] using congrArg
    (fun m : Measure ℝ => m.restrict (Ioi 0)) (Real.smul_map_volume_mul_left ha.ne')

lemma lintegral_positive_scaled (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a*(∫⁻ r in Ioi 0,f (a*r)) = ∫⁻ r in Ioi 0,f r := by
  have hh := congrArg (fun m : Measure ℝ => ∫⁻ r,f r ∂m) (smul_map_positive_volume ha)
  rw [lintegral_smul_measure,(measurableEmbedding_mulLeft₀ ha.ne').lintegral_map] at hh
  exact hh

theorem extended_radial_mass_scaled (w : ℝ → ℝ) (s : ℝ) :
    extendedRadialMass (fun r => w (Real.exp (-s/2)*r)-s) = extendedRadialMass w := by
  simp only [extendedRadialMass,radial_exp_scaled,
    ENNReal.ofReal_mul (Real.exp_pos (-s/2)).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_positive_scaled (fun r => ENNReal.ofReal (r*Real.exp (w r))) (Real.exp_pos _)

/-- Exact mass interchange, valid also when either mass is infinite. -/
theorem solution_family_extended_mass_swap (family : ∀ s, Solution s) (s : ℝ) :
    extendedRadialMass (family (-s)).v = extendedRadialMass (family s).u ∧
    extendedRadialMass (family (-s)).u = extendedRadialMass (family s).v := by
  constructor
  · rw [←extended_radial_mass_scaled ((family s).u) s]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(solution_family_swap family s (le_of_lt hr)).2]
  · rw [←extended_radial_mass_scaled ((family s).v) s]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(solution_family_swap family s (le_of_lt hr)).1]

theorem finite_mass_iff_extended {s : ℝ} (sol : Solution s) :
    FiniteMass sol ↔ extendedRadialMass sol.u ≠ ∞ ∧ extendedRadialMass sol.v ≠ ∞ := by
  rw [extended_radial_mass_ne_top_iff sol.equation_u.continuous,
    extended_radial_mass_ne_top_iff sol.equation_v.continuous]
  rfl

end RadialShooting

#print axioms RadialShooting.Solution.swapScale
#print axioms RadialShooting.solution_family_swap
#print axioms RadialShooting.radial_mass_scaled
#print axioms RadialShooting.total_mass_scaled
#print axioms RadialShooting.integrable_mass_scaled_iff
#print axioms RadialShooting.finite_mass_parameters_symmetric
#print axioms RadialShooting.solution_family_radial_mass_swap
#print axioms RadialShooting.solution_family_total_mass_swap
#print axioms RadialShooting.extended_radial_mass_ne_top_iff
#print axioms RadialShooting.extended_radial_mass_eq_integral
#print axioms RadialShooting.solution_family_extended_mass_swap
#print axioms RadialShooting.finite_mass_iff_extended
