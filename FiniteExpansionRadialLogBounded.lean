import FiniteExpansionRadialNormCongruence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace PlanarRadial

/-- Explicit finiteness data for the two suprema defining radialLogNorm. -/
def RadialLogBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → E) : Prop :=
  BddAbove ((fun r => ‖z r‖/radialLogWeight r) '' Ici 0) ∧
    BddAbove ((fun r => r*‖deriv z r‖) '' Ici 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem RadialLogBounded.of_pointwise {z : ℝ → E} {A D : ℝ}
    (hv : ∀ r ≥ 0, ‖z r‖/radialLogWeight r ≤ A)
    (hd : ∀ r ≥ 0, r*‖deriv z r‖ ≤ D) : RadialLogBounded z := by
  constructor
  · refine ⟨A,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hv r hr
  · refine ⟨D,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hd r hr

theorem RadialLogBounded.congr_on_nonnegative {f g : ℝ → E}
    (hf : RadialLogBounded f) (he : EqOn f g (Ici 0)) : RadialLogBounded g := by
  obtain ⟨A,hA⟩ := hf.1
  obtain ⟨D,hD⟩ := hf.2
  apply RadialLogBounded.of_pointwise (A := A) (D := D)
  · intro r hr
    rw [←he hr]
    exact hA ⟨r,hr,rfl⟩
  · intro r hr
    by_cases hr0 : r=0
    · have hh := hD ⟨(0:ℝ),by simp,rfl⟩
      simpa only [hr0,zero_mul] using hh
    · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have heq : f =ᶠ[𝓝 r] g := by
        filter_upwards [Ioi_mem_nhds hrp] with x hx
        exact he (show 0 ≤ x from le_of_lt hx)
      rw [←heq.deriv_eq]
      exact hD ⟨r,hr,rfl⟩

theorem RadialLogBounded.gauge_le {z : ℝ → E} (hz : RadialLogBounded z)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖z r‖/radialLogWeight r+r*‖deriv z r‖ ≤ radialLogNorm z := by
  exact add_le_add (le_csSup hz.1 ⟨r,hr,rfl⟩) (le_csSup hz.2 ⟨r,hr,rfl⟩)

theorem RadialLogBounded.norm_nonneg {z : ℝ → E} (hz : RadialLogBounded z) :
    0 ≤ radialLogNorm z := by
  have hn : 0 ≤ ‖z 0‖/radialLogWeight 0+(0:ℝ)*‖deriv z 0‖ := by
    exact add_nonneg (div_nonneg (_root_.norm_nonneg _) (radialLogWeight_pos le_rfl).le) (by simp)
  exact hn.trans (hz.gauge_le le_rfl)

end PlanarRadial

namespace RadialShooting
open PlanarRadial

/-- The two actual pointwise gauges, before taking any real supremum. -/
theorem RegularEquation.log_pointwise_of_majorant {w dw f g : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hg0 : ∀ r > 0, 0 ≤ g r)
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    (hfg : ∀ r > 0, |f r| ≤ g r) :
    ∀ r ≥ 0,
      |w r|/radialLogWeight r ≤ |w 0|+∫ t in Ioi 0,radialSourceWeight t*g t ∧
      r*|deriv w r| ≤ ∫ t in Ioi 0,radialSourceWeight t*g t := by
  have hsource : ∀ t > 0, ‖f t‖ ≤ (0:ℝ)*‖w t‖+g t := by
    simpa only [Real.norm_eq_abs,zero_mul,zero_add] using hfg
  have hv (r : ℝ) (hr : 0 ≤ r) :
      |w r|/radialLogWeight r ≤ |w 0|+∫ t in Ioi 0,radialSourceWeight t*g t := by
    have hh := volterra_log_bound (z := w) (f := f) (b := fun _ => 0) (g := g)
      eqn.continuous eqn.continuous_source continuousOn_const (by simp) hg0 hg
      (by simp) hsource
      (fun t ht => by simpa only [smul_eq_mul] using eqn.volterra ht) hr
    simpa only [mul_zero,integral_zero,Real.exp_zero,mul_one,Real.norm_eq_abs] using hh
  have hgrowth (r : ℝ) (hr : 0 ≤ r) :
      ‖w r‖ ≤ (|w 0|+∫ t in Ioi 0,radialSourceWeight t*g t)*radialLogWeight r := by
    simpa only [Real.norm_eq_abs] using
      (div_le_iff₀ (radialLogWeight_pos hr)).mp (hv r hr)
  have hsf := weighted_source_bound (z := w) (f := f) (b := fun _ => 0) (g := g)
    eqn.continuous_source (by simp) hg (by simp) hsource hgrowth
  have hflux : ∀ r ≥ 0, r • deriv w r=∫ t in 0..r,t • f t := by
    intro r hr
    simpa only [smul_eq_mul,←eqn.slope_eq_deriv hr,radialMass] using eqn.flux hr
  intro r hr
  refine ⟨hv r hr,?_⟩
  have hh := (radial_flux_norm_bound eqn.continuous_source hsf.1 hflux hr).trans hsf.2
  simpa only [mul_zero,integral_zero,zero_add,Real.norm_eq_abs] using hh

theorem RegularEquation.log_bounded_of_majorant {w dw f g : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hg0 : ∀ r > 0, 0 ≤ g r)
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    (hfg : ∀ r > 0, |f r| ≤ g r) : RadialLogBounded w := by
  have hh := eqn.log_pointwise_of_majorant hg0 hg hfg
  exact RadialLogBounded.of_pointwise
    (fun r hr => by simpa only [Real.norm_eq_abs] using (hh r hr).1)
    (fun r hr => by simpa only [Real.norm_eq_abs] using (hh r hr).2)

theorem ComplexPotentialData.weightedProfile_log_bounded_of_potential_equation
    (d : ComplexPotentialData) {y : LogProfileSpace} {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (he : y+d.banachPotential (fun r => Complex.ofReal (Z r))=0) :
    RadialLogBounded (weightedProfileReal d y) := by
  have hid : EqOn (weightedProfileReal d y) (fun r => -evenPotential Z r) (Ici 0) :=
    fun r hr => d.weightedProfile_eq_neg_potential hZ hi he hr
  have hh := ((regularEquation_evenPotential hZ).neg).log_bounded_of_majorant
    (fun r _ => abs_nonneg (Z r)) hi (fun r _ => by simp)
  exact hh.congr_on_nonnegative hid.symm

theorem ComplexPotentialData.weightedProfile_log_gauge_of_potential_equation
    (d : ComplexPotentialData) {y : LogProfileSpace} {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (he : y+d.banachPotential (fun r => Complex.ofReal (Z r))=0)
    {r : ℝ} (hr : 0 ≤ r) :
    |weightedProfileReal d y r|/radialLogWeight r+
      r*|deriv (weightedProfileReal d y) r| ≤
        2*(∫ t in Ioi 0,radialSourceWeight t*|Z t|) := by
  have hb := d.weightedProfile_log_bounded_of_potential_equation hZ hi he
  have hh := (hb.gauge_le hr).trans (d.weightedProfile_log_norm_of_potential_equation hZ hi he)
  simpa only [Real.norm_eq_abs] using hh

end RadialShooting

#print axioms PlanarRadial.RadialLogBounded
#print axioms PlanarRadial.RadialLogBounded.of_pointwise
#print axioms PlanarRadial.RadialLogBounded.congr_on_nonnegative
#print axioms PlanarRadial.RadialLogBounded.gauge_le
#print axioms PlanarRadial.RadialLogBounded.norm_nonneg
#print axioms RadialShooting.RegularEquation.log_pointwise_of_majorant
#print axioms RadialShooting.RegularEquation.log_bounded_of_majorant
#print axioms RadialShooting.ComplexPotentialData.weightedProfile_log_bounded_of_potential_equation
#print axioms RadialShooting.ComplexPotentialData.weightedProfile_log_gauge_of_potential_equation
