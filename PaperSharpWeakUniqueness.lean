import PaperCoupledWeakRepresentatives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction.ActualLinearBackground
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N → E)}

/-- The original sharp system is unique among all H01 weak representatives,
not only those already supplied with a continuous representative. Equality
of representatives is correctly stated almost everywhere; c is literally equal. -/
theorem sharp_weak_unique_of_continuous_unique
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    {f g u₀ v₀ : E → ℝ} {c₀ r : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hUnique : ∀ U V c,d.SharpSolution z χ f g U V c r →
      EqOn U u₀ (closure Ω) ∧ EqOn V v₀ (closure Ω) ∧ c=c₀)
    {u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hu : IsH01Poisson Ω
      (fun x => d.sharpPotentialU z x*v x+(f x+∑j,c j*d.testingWeight χ j x)) u)
    (hv : IsH01Poisson Ω
      (fun x => d.sharpPotentialV z x*u x+(g x+∑j,c j*d.testingWeight χ j x)) v)
    (hm : ∀j,(∫x in Ω,d.testingWeight χ j x*(u x+v x))=r j) :
    u =ᵐ[volume.restrict Ω] u₀ ∧ v =ᵐ[volume.restrict Ω] v₀ ∧ c=c₀ := by
  have hQ : ∀j,ContinuousOn (d.testingWeight χ j) (closure Ω) := by
    intro j
    exact (RadialPower.ProjectedLinear.translationTestingWeight_contDiff
      hχ hnear _ _ _).continuous.continuousOn
  obtain ⟨U,V,hU,hV,hS⟩ := prescribed_coupled_continuous_representatives
    hΩ hb hgraph (d.sharpPotentialU_continuous z) (d.sharpPotentialV_continuous z)
    hf hg hQ hu hv hm
  obtain ⟨heU,heV,heC⟩ := hUnique U V c hS
  have haU : U =ᵐ[volume.restrict Ω] u₀ := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact heU (subset_closure hx)
  have haV : V =ᵐ[volume.restrict Ω] v₀ := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact heV (subset_closure hx)
  exact ⟨hU.symm.trans haU,hV.symm.trans haV,heC⟩

end PlanarArxiv.Construction.ActualLinearBackground
