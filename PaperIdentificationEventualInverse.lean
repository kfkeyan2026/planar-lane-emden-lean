import PaperLemma514
import PaperMulticoreEntryShift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarRadial RadialShooting
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original logarithmic inverse applies to the actual eventual
coefficients without imposing any condition on a finite initial segment. -/
theorem eventual_logarithmic_inverse {κ m C:ℝ} (hκ:0<κ) (hm:2 < m)
    (c₁ c₂:ℕ→Plane→ℝ)
    (hc:∀ᶠn in atTop,Measurable (c₁ n) ∧ Measurable (c₂ n) ∧
      (∀z,0≤c₁ n z ∧ c₁ n z≤C*(1+‖z‖)^(-m)) ∧
      (∀z,0≤c₂ n z ∧ c₂ n z≤C*(1+‖z‖)^(-m)))
    (hl₁:LocalCoefficientLimit c₁ (radialCoefficientV (massRatioParameter globalSolution κ)))
    (hl₂:LocalCoefficientLimit c₂ (radialCoefficientU (massRatioParameter globalSolution κ))) :
    ∃D>0,∀ᶠn in atTop,∀u v h₁ h₂:Plane→ℝ,
      InLogPairSpace u v→InLogPairSpace h₁ h₂→
      DifferentiableAt ℝ v 0→DifferentiableAt ℝ h₂ 0→
      (∀y,u y=bridgePotential (fun z=>c₁ n z*v z) y+h₁ y)→
      (∀y,v y=bridgePotential (fun z=>c₂ n z*u z) y+h₂ y)→
      u 0=0→v 0=0→
      logPairNorm u v≤D*(logPairNorm h₁ h₂+‖gradient h₂ 0‖+‖gradient v 0‖) := by
  obtain ⟨N,hN⟩:=eventually_atTop.mp hc
  have hlim₁:LocalCoefficientLimit (fun n=>c₁ (n+N))
      (radialCoefficientV (massRatioParameter globalSolution κ)) := by
    intro R η hR hη
    obtain ⟨K,hK⟩:=eventually_atTop.mp (hl₁ R η hR hη)
    exact eventually_atTop.mpr ⟨K,fun n hn=>hK (n+N) (by omega)⟩
  have hlim₂:LocalCoefficientLimit (fun n=>c₂ (n+N))
      (radialCoefficientU (massRatioParameter globalSolution κ)) := by
    intro R η hR hη
    obtain ⟨K,hK⟩:=eventually_atTop.mp (hl₂ R η hR hη)
    exact eventually_atTop.mpr ⟨K,fun n hn=>hK (n+N) (by omega)⟩
  obtain ⟨D,hD,he⟩:=lemma_5_14_original hκ hm (fun n=>c₁ (n+N)) (fun n=>c₂ (n+N))
    (fun n=>(hN (n+N) (by omega)).1)
    (fun n=>(hN (n+N) (by omega)).2.1)
    (fun n=>(hN (n+N) (by omega)).2.2.1)
    (fun n=>(hN (n+N) (by omega)).2.2.2) hlim₁ hlim₂
  exact ⟨D,hD,eventually_of_nat_shift N he⟩

end PlanarArxiv.Multicore
