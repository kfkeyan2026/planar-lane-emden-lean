import PaperArbitraryScaleCircle
import PaperFiniteSuperlevelPohozaevBulk
import PaperScalarPoleMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectedLinear RadialPower.ReducedEquations RadialPower.ReversePohozaev
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

theorem inverse_energy_circle_flux_zero (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (Z:∀n,Solution D (p n) (q n))
    (hPE:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop atTop)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (c d:closure D.region→ℝ)
    (G:ScaledGreenPairData D hg p q (fun n=>(solutionEnergy (Z n))⁻¹) Z F c d)
    {a:Plane} {r:ℝ} (hr:0<r) (hball:closedBall a r⊆D.region)
    (hSF:∀z∈F,(z:Plane)∉sphere a r) :
    actualCrossFlux (fun z=>∑i∈F,c i*Perron.green D hg z i)
      (fun z=>∑i∈F,d i*Perron.green D hg z i) a r=0 := by
  have hp0 n : 0<p n := by linarith [hp n]
  have hq0 n : 0<q n := by linarith [hq n]
  have hs n : 0 ≤ (solutionEnergy (Z n))⁻¹ := (inv_pos.mpr (actual_energy_pos D (hp n) (hq n) (Z n))).le
  have hcross := G.circle_cross_flux_limit hF hr hball hSF
  have henergy := G.circle_nonlinear_vanish hp0 hq0 hs hF hr hball hSF
  have hzero := circle_integral_zero_of_uniform_zero (r^2)
    (fun n θ=>(solutionEnergy (Z n))⁻¹^2*nonlinearEnergy (p n) (q n) (Z n).u (Z n).v (physicalCircle a r θ)) henergy
  have hsum := hcross.add hzero
  simp only [add_zero] at hsum
  have hactual := hsum.congr' (Eventually.of_forall fun n=>
    solution_scaled_radial_identity D (hp0 n) (hq0 n) (Z n) (solutionEnergy (Z n))⁻¹ hr hball)
  exact tendsto_nhds_unique hactual (inverse_energy_pohozaev_bulk_zero D p q hp hq Z hPE hball)

/-- If P E diverged, every actual pair of normalized source coefficients
would have zero product, by the genuine radial flux and logarithmic pole expansion. -/
theorem inverse_energy_atomic_products_zero (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (Z:∀n,Solution D (p n) (q n))
    (hPE:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop atTop)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (c d:closure D.region→ℝ)
    (G:ScaledGreenPairData D hg p q (fun n=>(solutionEnergy (Z n))⁻¹) Z F c d) :
    ∀a∈F,c a*d a=0 := by
  classical
  intro a ha
  have h := finite_green_mass_product_of_local_flux D hg F Subtype.val c d ha hF
    (fun b hb he=>(Finset.mem_erase.mp hb).1 (Subtype.ext he.symm)) (θ:=0) (by
      intro r hr hball hsep
      have hSF : ∀z∈F,(z:Plane)∉sphere (a:Plane) r := by
        intro z hz hzs
        have he := mem_sphere.mp hzs
        by_cases hza:z=a
        · subst z
          simp only [dist_self] at he
          linarith
        · have hd := hsep z (Finset.mem_erase.mpr ⟨hza,hz⟩)
          change r<dist (z:Plane) (a:Plane) at hd
          linarith
      have hz := inverse_energy_circle_flux_zero D hg p q hp hq Z hPE F hF c d G hr hball hSF
      change scalarCircleFlux (a:Plane) r (fun z=>∑i∈F,c i*Perron.green D hg z i)
        (fun z=>∑i∈F,d i*Perron.green D hg z i)=0 at hz
      simpa only [mul_zero] using hz)
  simpa only [mul_zero] using h

end PlanarArxiv.Concentration
