import PaperPohozaevMassLimit
import PaperFiniteSuperlevelNormalizedMeasures

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open RadialPower.ReducedEquations
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The actual radial bulk, divided by E², vanishes on any interior disk
along a putative sequence P E→∞. The full-domain energy gives its majorant. -/
theorem inverse_energy_pohozaev_bulk_zero (D:Domain)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (Z:∀n,Solution D (p n) (q n))
    (hPE:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop atTop)
    {a:Plane} {r:ℝ} (hball:closedBall a r⊆D.region) :
    Tendsto (fun n=>2*(solutionEnergy (Z n))⁻¹^2*
      (∫x in closedBall a r,nonlinearEnergy (p n) (q n) (Z n).u (Z n).v x))
      atTop (𝓝 0) := by
  have hE n := actual_energy_pos D (hp n) (hq n) (Z n)
  have hp0 n : 0<p n := by linarith [hp n]
  have hq0 n : 0<q n := by linarith [hq n]
  have hP n : 0<P (p n) (q n) := by
    have hpn := hp0 n
    have hqn := hq0 n
    unfold P
    positivity
  have hpower (n:ℕ) :
      0 ≤ (∫x in closedBall a r,((Z n).u x)^(q n+1)) ∧
      (∫x in closedBall a r,((Z n).u x)^(q n+1)) ≤ solutionEnergy (Z n) ∧
      0 ≤ (∫x in closedBall a r,((Z n).v x)^(p n+1)) ∧
      (∫x in closedBall a r,((Z n).v x)^(p n+1)) ≤ solutionEnergy (Z n) := by
    obtain ⟨_,heV,heUV⟩ := LevelTest.solution_energy D (hp n) (hq n) (Z n)
    change solutionEnergy (Z n)=_ at heV
    have hu := domain_positive_power_integrable D (Z n).continuous_u (by linarith [hq n] : 0<q n+1)
    have hv := domain_positive_power_integrable D (Z n).continuous_v (by linarith [hp n] : 0<p n+1)
    have hu0 : ∀x∈D.region,0 ≤ ((Z n).u x)^(q n+1) := fun x hx=>Real.rpow_nonneg ((Z n).positive_u x hx).le _
    have hv0 : ∀x∈D.region,0 ≤ ((Z n).v x)^(p n+1) := fun x hx=>Real.rpow_nonneg ((Z n).positive_v x hx).le _
    refine ⟨setIntegral_nonneg measurableSet_closedBall (fun x hx=>hu0 x (hball hx)),?_,
      setIntegral_nonneg measurableSet_closedBall (fun x hx=>hv0 x (hball hx)),?_⟩
    · rw [heV,heUV]
      exact setIntegral_mono_set hu ((ae_restrict_mem D.isOpen.measurableSet).mono hu0) (Eventually.of_forall hball)
    · rw [heV]
      exact setIntegral_mono_set hv ((ae_restrict_mem D.isOpen.measurableSet).mono hv0) (Eventually.of_forall hball)
  have hbound n :
      0 ≤ 2*(solutionEnergy (Z n))⁻¹^2*(∫x in closedBall a r,nonlinearEnergy (p n) (q n) (Z n).u (Z n).v x) ∧
      2*(solutionEnergy (Z n))⁻¹^2*(∫x in closedBall a r,nonlinearEnergy (p n) (q n) (Z n).u (Z n).v x)
        ≤ 8/(P (p n) (q n)*solutionEnergy (Z n)) := by
    rw [solution_nonlinearEnergy_integral D (hp0 n) (hq0 n) (Z n) hball]
    obtain ⟨hU0,hUE,hV0,hVE⟩ := hpower n
    have hEn := hE n
    have hPn := hP n
    have hpn := hp0 n
    have hqn := hq0 n
    have hc := harmonic_coefficient_bound (hp0 n) (hq0 n)
    have hcp : P (p n) (q n)/(p n+1) ≤ 2 := (le_abs_self _).trans hc.1
    have hcq : P (p n) (q n)/(q n+1) ≤ 2 := (le_abs_self _).trans hc.2
    constructor
    · positivity
    · calc
        _ ≤ 2*(solutionEnergy (Z n))⁻¹^2*
            (solutionEnergy (Z n)/(q n+1)+solutionEnergy (Z n)/(p n+1)) := by
          gcongr
        _ = (2/(P (p n) (q n)*solutionEnergy (Z n)))*
            (P (p n) (q n)/(q n+1)+P (p n) (q n)/(p n+1)) := by
          field_simp [(hE n).ne',(hP n).ne']
        _ ≤ (2/(P (p n) (q n)*solutionEnergy (Z n)))*4 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
  exact squeeze_zero (fun n=>(hbound n).1) (fun n=>(hbound n).2) (hPE.const_div_atTop 8)

end PlanarArxiv.Concentration
