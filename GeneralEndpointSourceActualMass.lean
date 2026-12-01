import GeneralEndpointSourceScalar
import GeneralEndpointSourceSmallPeak
import AllPathSourceRobinActualProductLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.GeneralEndpointSource
open EnergyGrowth CommonConcentration AllPathSourceRobin NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Literal endpoint source constants and the lower limit of the larger
physical peak. All quantities belong to the same original solutions. -/
structure EndpointSourceMassLimits (D : Domain) (p q : ℕ→ℝ)
    (Z : ∀n,Solution D (p n) (q n)) : Prop where
  energy : Tendsto (fun n=>p n*solutionEnergy (Z n)) atTop (𝓝 (4*Real.pi*Real.exp 1))
  first_source : Tendsto (fun n=>p n*(∫x in D.region,((Z n).v x)^(p n)))
    atTop (𝓝 (4*Real.pi))
  second_source : Tendsto (fun n=>p n*(∫x in D.region,((Z n).u x)^(q n)))
    atTop (𝓝 (4*Real.pi*Real.exp 1))
  large_peak : ((Real.exp 1 : ℝ) : EReal) ≤
    liminf (fun n=>((peak D (Z n).v : ℝ) : EReal)) atTop

/-- Actual Holder bounds and the small-peak limit squeeze the second
source/energy ratio to one. The actual source product then determines
the first ratio, without a bound on the larger peak. -/
theorem actual_endpoint_source_mass_limits_of_product (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)))
    (hproduct : Tendsto (fun n=>
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
        (solutionEnergy (Z n))^2) atTop (𝓝 ((Real.exp 1)⁻¹)))
    (hr : Tendsto (fun n=>q n/p n) atTop atTop) :
    EndpointSourceMassLimits D p q Z := by
  let E := fun n=>solutionEnergy (Z n)
  let α := fun n=>∫x in D.region,((Z n).v x)^(p n)
  let β := fun n=>∫x in D.region,((Z n).u x)^(q n)
  have hE : ∀n,0<E n := fun n=>(actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have he : Tendsto (fun n=>p n*E n) atTop (𝓝 (4*Real.pi*Real.exp 1)) := by
    have hh := endpoint_energy_scale (fun n=>by linarith [hp n])
      (fun n=>by linarith [hq n]) hr hEt
    have hk : (8*Real.pi*Real.exp 1)/2=4*Real.pi*Real.exp 1 := by ring
    simpa only [hk,E] using hh
  have hM := actual_small_peak_endpoint D hg p q hp hq hpt hqt Z hEt hr
  have hEt' : Tendsto (fun n=>(2*q n*p n/(q n+p n))*E n)
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    convert! hEt using 1
    funext n
    dsimp only [E]
    ring
  have hF := energy_holder_factor_tendsto_one
    (show 0 < max (volume.real D.region) 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    hq hp hqt hpt hE hEt'
  obtain ⟨hβ,hα⟩ := source_ratio_squeeze hE
    (fun n=>peak_pos D (Z n).continuous_u (Z n).positive_u)
    (fun n=>(actual_energy_le_peaks_sources D hg (hp n) (hq n) (Z n)).1)
    (fun n=>(actual_source_upper_factors D hg (hp n) (hq n) (Z n)).2) hM hF hproduct
  have hαmass : Tendsto (fun n=>p n*α n) atTop (𝓝 (4*Real.pi)) := by
    convert! he.mul hα using 1
    · funext n
      have hn := (hE n).ne'
      dsimp only [E] at hn
      dsimp only [α,E]
      field_simp [hn]
    · have hn := Real.exp_ne_zero (1:ℝ)
      field_simp
  have hβmass : Tendsto (fun n=>p n*β n) atTop (𝓝 (4*Real.pi*Real.exp 1)) := by
    convert! he.mul hβ using 1
    · funext n
      have hn := (hE n).ne'
      dsimp only [E] at hn
      dsimp only [β,E]
      field_simp [hn]
    · ring
  have hpeak := peak_liminf_of_source_ratio
    (show 0<(Real.exp 1)⁻¹ from inv_pos.mpr (Real.exp_pos _))
    (fun n=>positive_domain_power_integral D (by linarith [hp n]) (Z n).continuous_v (Z n).positive_v)
    (fun n=>(actual_energy_le_peaks_sources D hg (hp n) (hq n) (Z n)).2) hα
  exact ⟨he,hαmass,hβmass,by simpa only [inv_inv] using hpeak⟩

end PlanarPDE.GeneralEndpointSource
