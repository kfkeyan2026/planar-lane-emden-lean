import PaperBoundaryStressLower
import PaperConformalPohozaev
import PaperPeakProductLiminf

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace PlanarPDE
open PlanarPDE.AllPathSourceRobin PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
open scoped Topology RealInnerProductSpace
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- The genuine conformal flux argument, after a fixed outward conformal
field has been supplied. No source, boundary derivative, flux, or energy
estimate is an input to this intermediate result. -/
theorem actual_conformal_source_and_energy_bounds (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (X : E→E) (hX : ContDiffOn ℝ 1 X (closure D.region))
    (hCR : ∀x∈D.region,ConformalDifferential (fderiv ℝ X x))
    {c₀ : ℝ} (hc₀ : 0<c₀)
    (hout : ∀A : BoundaryGaussChart D.region,∀s∈Ioo A.left A.right,
      c₀ ≤ ⟪X (A.chart (s,0)),graphUnitNormal A s⟫_ℝ) :
    ∃C>0,∀p q : ℝ,2 ≤ p → 2 ≤ q → ∀Z : Solution D p q,
      (∫y in D.region,(Z.v y)^p)*(∫y in D.region,(Z.u y)^q) ≤ C*sigma p q*solutionEnergy Z ∧
      P p q*solutionEnergy Z ≤ 2*C*peak D Z.u*peak D Z.v := by
  obtain ⟨Γ,hΓ⟩ := C2_exists_monotone_boundary_gauss_functional D hg
  have hXb := hX.continuousOn.mono frontier_subset_closure
  have hfluxpos := gauss_flux_positive_of_outward Γ hΓ hXb hc₀ hout
  obtain ⟨k,hk,hlower⟩ := actual_boundary_stress_flux_lower D hg hconn
  obtain ⟨B,hB,hupper⟩ := conformal_boundary_flux_upper D hg X hX hCR
  let C := B/(k*Γ.flux X)
  have hC : 0<C := div_pos hB (mul_pos hk hfluxpos)
  refine ⟨C,hC,?_⟩
  intro p q hp hq Z
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hlow := hlower Γ hΓ X hXb (fun A s hs=>(hc₀.le.trans (hout A s hs))) p q hp hq Z
  have hup := hupper Γ p q hp hq Z
  have hsrc : (∫y in D.region,(Z.v y)^p)*(∫y in D.region,(Z.u y)^q) ≤
      C*sigma p q*solutionEnergy Z := by
    have hh : ((∫y in D.region,(Z.v y)^p)*(∫y in D.region,(Z.u y)^q))*(k*Γ.flux X) ≤
        B*sigma p q*solutionEnergy Z := by nlinarith only [hlow.trans hup]
    have hd := (le_div_iff₀ (mul_pos hk hfluxpos)).mpr hh
    convert! hd using 1
    dsimp only [C]
    ring
  refine ⟨hsrc,?_⟩
  have hmass := Concentration.solution_source_integrals_pos D hp0 hq0 Z
  have hpeak := (div_le_iff₀ (mul_pos hmass.1 hmass.2)).mp
    (Concentration.solution_peak_product_lower D (by linarith) (by linarith) Z)
  obtain ⟨_,hEV,_⟩ := LevelTest.solution_energy D (by linarith : 1<p) (by linarith : 1<q) Z
  have hE : 0<solutionEnergy Z := by
    change solutionEnergy Z=(∫y in D.region,(Z.v y)^(p+1)) at hEV
    rw [hEV]
    exact domain_positive_power_integral_pos D Z.continuous_v Z.positive_v (by linarith)
  exact conformal_energy_bound hp0 hq0 hE
    (peak_pos D Z.continuous_u Z.positive_u).le (peak_pos D Z.continuous_v Z.positive_v).le
    hC.le hpeak hsrc

end PlanarArxiv.BoundaryFlux
