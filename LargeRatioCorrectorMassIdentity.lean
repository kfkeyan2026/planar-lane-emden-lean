import LargeRatioCorrectorPohozaevBoundary
import LargeRatioCorrectorEnergyMoments
import FiniteExpansionFiniteMomentExpansion
import MatchingLeadingConstants

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem negative_regular_equation_slope_limit {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw (fun r => -f r))
    (hi : IntegrableOn (fun r => r*f r) (Ioi 0)) :
    Tendsto (fun r => r*dw r) atTop (𝓝 (-(∫r in Ioi 0,r*f r))) := by
  apply ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).neg).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have hh := h.flux hr
  dsimp only [radialMass] at hh
  rw [hh,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- An exact mass identity for the actual first corrector. It is proved
directly from the linearized ODE, genuine integrable moments and vanishing
boundary terms, rather than assuming an expansion of a finite-p identity. -/
theorem actual_first_corrector_mass_identity {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {κ : ℝ} (hκ : 1 ≤ κ) :
    let sol := globalSolution s
    let a := shootingMassA globalSolution s
    let b := shootingMassB globalSolution s
    let a1 := (sol.correctorMomentTuple hs κ).1.1
    let b1 := (sol.correctorMomentTuple hs κ).1.2
    let EV := ∫r in Ioi 0,r*(Real.exp (sol.v r)*sol.v r)
    let EU := ∫r in Ioi 0,r*(Real.exp (sol.u r)*sol.u r)
    (b-2)*a1+(a-2)*b1 = 2*(EV-a+(EU-b)/κ) := by
  let sol := globalSolution s
  let L := firstCorrector sol hs κ
  let fA := fun r:ℝ => Real.exp (sol.v r)*(L.Y r-(sol.v r)^2/2)
  let fB := fun r:ℝ => Real.exp (sol.u r)*(L.X r-(sol.u r)^2/(2*κ))
  let a := shootingMassA globalSolution s
  let b := shootingMassB globalSolution s
  let a1 := ∫r in Ioi 0,r*fA r
  let b1 := ∫r in Ioi 0,r*fB r
  let EV := ∫r in Ioi 0,r*(Real.exp (sol.v r)*sol.v r)
  let EU := ∫r in Ioi 0,r*(Real.exp (sol.u r)*sol.u r)
  have hmi := firstCorrector_mass_integrable sol hs κ
  have hAi : IntegrableOn (fun r => r*fA r) (Ioi 0) := hmi.1
  have hBi : IntegrableOn (fun r => r*fB r) (Ioi 0) := hmi.2.2.1
  have hei := actual_profile_energy_moments_integrable sol hs
  have hpotfun : (fun r => r*correctorPohozaevPotential sol hs κ r) =
      (fun r => r*fA r+r*fB r+
        (r*(Real.exp (sol.v r)*sol.v r)-r*Real.exp (sol.v r))+
        (r*(Real.exp (sol.u r)*sol.u r)-r*Real.exp (sol.u r))/κ) := by
    ext r
    dsimp [correctorPohozaevPotential,fA,fB,L]
    ring
  have hpi : IntegrableOn (fun r => r*correctorPohozaevPotential sol hs κ r) (Ioi 0) := by
    rw [hpotfun]
    exact ((hAi.add hBi).add (hei.2.sub hs.2)).add ((hei.1.sub hs.1).div_const κ)
  have hPint : (∫r in Ioi 0,r*correctorPohozaevPotential sol hs κ r)=
      a1+b1+EV-a+(EU-b)/κ := by
    have h₁ := integral_add ((hAi.add hBi).add (hei.2.sub hs.2)) ((hei.1.sub hs.1).div_const κ)
    have h₂ := integral_add (hAi.add hBi) (hei.2.sub hs.2)
    have h₃ := integral_add hAi hBi
    have h₄ := integral_sub hei.2 hs.2
    have h₅ := integral_sub hei.1 hs.1
    simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ h₃ h₄ h₅
    rw [hpotfun,h₁,h₂,h₃,h₄,integral_div,h₅]
    dsimp only [a1,b1,EV,EU,a,b,shootingMassA,shootingMassB,sol]
    ring
  have hdu : Tendsto (fun r => r*sol.du r) atTop (𝓝 (-a)) :=
    negative_regular_equation_slope_limit sol.equation_u hs.2
  have hdv : Tendsto (fun r => r*sol.dv r) atTop (𝓝 (-b)) :=
    negative_regular_equation_slope_limit sol.equation_v hs.1
  have hXeq : RegularEquation L.X L.dX (fun r => -fA r) :=
    L.equation_X.congr_source (by intro r _;dsimp [fA,correctorForcingX];ring)
  have hYeq : RegularEquation L.Y L.dY (fun r => -fB r) :=
    L.equation_Y.congr_source (by intro r _;dsimp [fB,correctorForcingY];ring)
  have hdX := negative_regular_equation_slope_limit hXeq hAi
  have hdY := negative_regular_equation_slope_limit hYeq hBi
  change Tendsto (fun r => r*L.dX r) atTop (𝓝 (-a1)) at hdX
  change Tendsto (fun r => r*L.dY r) atTop (𝓝 (-b1)) at hdY
  have hlimF : Tendsto (correctorPohozaevFlux sol hs κ) atTop (𝓝 (a*b1+b*a1)) := by
    have hh := ((hdu.mul hdY).add (hdv.mul hdX)).add
      (actual_corrector_pohozaev_potential_boundary hs hκ)
    convert! hh using 1
    · ext r
      dsimp [correctorPohozaevFlux,L]
      ring
    · ring
  have hlimI : Tendsto (correctorPohozaevFlux sol hs κ) atTop
      (𝓝 (2*(a1+b1+EV-a+(EU-b)/κ))) := by
    have hh := (intervalIntegral_tendsto_integral_Ioi 0 hpi tendsto_id).const_mul 2
    rw [hPint] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact (actual_corrector_pohozaev_identity sol hs κ hr).symm
  have hid := tendsto_nhds_unique hlimF hlimI
  change (b-2)*a1+(a-2)*b1=2*(EV-a+(EU-b)/κ)
  linarith

/-- At the prescribed mass ratio the exact identity has the original
coefficient combination a1 + κ² b1. -/
theorem prescribed_ratio_first_corrector_mass_identity {κ : ℝ} (hκ : 1 ≤ κ) :
    let s := massRatioParameter globalSolution κ
    let sol := globalSolution s
    let EV := ∫r in Ioi 0,r*(Real.exp (sol.v r)*sol.v r)
    let EU := ∫r in Ioi 0,r*(Real.exp (sol.u r)*sol.u r)
    (correctorMomentFamily globalSolution κ s).1.1+
      κ^2*(correctorMomentFamily globalSolution κ s).1.2 =
      κ*(EV-2*(1+κ))+(EU-2*(1+1/κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hs := (massRatioParameter_spec globalSolution hκ0).1
  have hh := actual_first_corrector_mass_identity hs hκ
  have hm := massRatioParameter_masses globalSolution hκ0
  dsimp only at hh ⊢
  rw [hm.1,hm.2] at hh
  simp only [correctorMomentFamily,dif_pos hs]
  let A := ((globalSolution (massRatioParameter globalSolution κ)).correctorMomentTuple hs κ).1.1
  let B := ((globalSolution (massRatioParameter globalSolution κ)).correctorMomentTuple hs κ).1.2
  let EV := ∫r in Ioi 0,r*(Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r)*
    (globalSolution (massRatioParameter globalSolution κ)).v r)
  let EU := ∫r in Ioi 0,r*(Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u r)*
    (globalSolution (massRatioParameter globalSolution κ)).u r)
  change (2*(1+1/κ)-2)*A+(2*(1+κ)-2)*B=2*(EV-2*(1+κ)+(EU-2*(1+1/κ))/κ) at hh
  change A+κ^2*B=κ*(EV-2*(1+κ))+(EU-2*(1+1/κ))
  field_simp [hκ0.ne'] at hh ⊢
  nlinarith

end RadialShooting.LargeRatioCorrector
