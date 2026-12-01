import FinitePowerUniformFlux
import FinitePowerCrossing
import FiniteExpansionArgumentDecayUniform

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.IndividualPeaks

/-- The actual finite profiles retain the strict entire-mass flux margin
on the whole unbounded radial tail. No radial derivative bound is assumed. -/
theorem uniform_finite_profile_flux {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃R P : ℝ,1 ≤ R ∧ 0 < P ∧ ∀p κ s : ℝ,P ≤ p →
      κ∈Icc k₀ k₁ → s∈Icc l u →
      1 < p ∧ 1 < κ*p ∧ ∀a : PowerSolution p (κ*p) s,∀r : ℝ,R ≤ r →
        m < -r*a.du r ∧ m < -r*a.dv r := by
  obtain ⟨R,δ,hR,hδ,hflux⟩ := finite_power_uniform_supercritical_flux
    globalSolution hJ.endpoints.1 hJ.endpoints.2 hJ.marginA hJ.marginB
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨R,P,hR,hP,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hpd,hqd,_hs⟩ := hcut p κ s hp hκ.1 hs.1
  refine ⟨hp1,hq1,?_⟩
  intro a r hr
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hr0 : 0 ≤ r := hR0.trans hr
  have hbase := hflux p (κ*p) s (zero_lt_one.trans hp1)
    (zero_lt_one.trans hq1) hpd hqd hs a
  have hu := a.negative_equation_u.flux_monotone
    (fun t _=>powerSource_nonneg p (a.v t)) hR0 hr0 hr
  have hv := a.negative_equation_v.flux_monotone
    (fun t _=>powerSource_nonneg (κ*p) (a.u t)) hR0 hr0 hr
  constructor <;> nlinarith only [hbase.1,hbase.2,hu,hv]

/-- The genuine slope has the expected inverse-radius negative bound. -/
theorem finite_profile_slope_of_flux {p q s m r : ℝ} (a : PowerSolution p q s)
    (hr : 0 < r) (hu : m ≤ -r*a.du r) (hv : m ≤ -r*a.dv r) :
    a.du r ≤ -m/r ∧ a.dv r ≤ -m/r := by
  constructor
  · apply (le_div_iff₀ hr).mpr
    nlinarith only [hu]
  · apply (le_div_iff₀ hr).mpr
    nlinarith only [hv]

end RadialPower.IndividualPeaks
