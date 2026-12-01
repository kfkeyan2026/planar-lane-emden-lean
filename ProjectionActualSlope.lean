import ProjectionActualRadialODE
import FiniteExpansionRadialLogBounded
import FiniteExpansionUniformFamily
import FinitePowerTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.ProjectionTail

/-- The common source majorant controls actual fluxes and both literal
full masses. Neither a mass bound nor a slope bound is assumed. -/
theorem uniform_mass_and_slope {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      0 ≤ massA a ∧ 0 ≤ massB a ∧ massA a+massB a ≤ C ∧
      ∀ r > 0, |deriv a.u r|+|deriv a.v r| ≤ C/r := by
  obtain ⟨P,D,K,hP,hD,_hK,hbound⟩ := hJ.uniform_bounds hk₀ hm
  let g : ℝ → ℝ := fun t => D*(1+t)^(-m)
  let H := ∫ t in Ioi 0, radialSourceWeight t*g t
  have hg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t :=
    mul_nonneg hD.le (Real.rpow_nonneg (by linarith) _)
  have hi : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0) :=
    radial_source_decay_integrable hm hD.le
  have hH : 0 ≤ H := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (radialSourceWeight_nonneg ht.le) (hg t ht.le)
  refine ⟨P,2*H+1,hP,by positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hstart,hsrc⟩ := hbound p κ s hp hκ hs
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a
  have htail := a.exact_logarithmic_tail (zero_lt_one.trans hp1) (zero_lt_one.trans hq1) hstart
  have hu (t : ℝ) (ht : 0 ≤ t) : powerSource p (a.v t) ≤ g t :=
    (le_add_of_nonneg_right (powerSource_nonneg (κ*p) (a.u t))).trans (hsrc a t ht).1
  have hv (t : ℝ) (ht : 0 ≤ t) : powerSource (κ*p) (a.u t) ≤ g t :=
    (le_add_of_nonneg_left (powerSource_nonneg p (a.v t))).trans (hsrc a t ht).1
  have hmu : massA a ≤ H := by
    apply integral_mono_ae htail.1 hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mul_le_mul_of_nonneg_left (hu t ht.le) ht.le).trans
      (mul_le_mul_of_nonneg_right radialSourceWeight_ge_self (hg t ht.le))
  have hmv : massB a ≤ H := by
    apply integral_mono_ae htail.2.1 hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mul_le_mul_of_nonneg_left (hv t ht.le) ht.le).trans
      (mul_le_mul_of_nonneg_right radialSourceWeight_ge_self (hg t ht.le))
  refine ⟨?_,?_,by linarith,?_⟩
  · exact htail.2.2.2.2.1.le
  · exact htail.2.2.2.2.2.1.le
  · intro r hr
    have hU := (a.equation_u.log_pointwise_of_majorant (fun t ht => hg t ht.le) hi
      (fun t ht => by simpa only [abs_neg,abs_of_nonneg (powerSource_nonneg _ _)] using hu t ht.le) r hr.le).2
    have hV := (a.equation_v.log_pointwise_of_majorant (fun t ht => hg t ht.le) hi
      (fun t ht => by simpa only [abs_neg,abs_of_nonneg (powerSource_nonneg _ _)] using hv t ht.le) r hr.le).2
    apply (le_div_iff₀ hr).mpr
    change r*|deriv a.u r| ≤ H at hU
    change r*|deriv a.v r| ≤ H at hV
    nlinarith

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.uniform_mass_and_slope
