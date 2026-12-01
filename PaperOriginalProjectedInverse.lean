import PaperActualCompleteInverseFamily
import PaperActualBackgroundFamily
import LinearOriginalRadialCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open ProjectedLinear Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The projected inverse on the original actual matching branch.
The common geometric radius, original rho/2rho cutoff, background constants,
threshold and estimate constant are all constructed before p. For every
sufficiently large p an actual matching background family and the same
inverse operator are produced, with all solution and parameter conclusions.
No background, matching solution, kernel triviality or inverse is assumed. -/
theorem original_projected_inverse {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2+σ < m) {K : Set (Fin N→E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η < m-2) :
    ∃ ρ : ℝ,∃ χ : ℝ→ℝ,∃ H Cg P C : ℝ,
      0<ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ s,χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s,|χ s|≤1) ∧
      (∀ s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀ s,2*ρ ≤ s → χ s=0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),χ s=1) ∧
      (∀ ξ∈K,∀ i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ ξ∈K,∀ i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0≤H ∧ 0<Cg ∧ 0<P ∧ 0<C ∧
      ∀ p : ℝ,P≤p →
        ∃ d : (Icc k₀ k₁ × K) →
          ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
          (∀ t,(d t).p=p) ∧ (∀ t,(d t).κ=t.1) ∧ (∀ t,(d t).ξ=t.2) ∧
          (∀ t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
            (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖<1) ∧
          ∃ S : (Icc k₀ k₁ × K) →
            ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
            (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
            FullInverseOperatorContinuity S ∧
            ∀ t (f g : closure Ω →ᵇ ℝ),
              (d t).InverseConclusion χ σ η C (closedDatumExtension f) (closedDatumExtension g)
                (closedDatumExtension (S t (f,g)).1.1) (closedDatumExtension (S t (f,g)).1.2)
                (S t (f,g)).2 := by
  obtain ⟨ρ,hρ,hinside,hsep,χ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hnear,hcut2,hcut3⟩ :=
    compact_configuration_original_cutoff hΩ hK hsub
  obtain ⟨H,Cg,PB,hH,hCg,hPB,hbackground⟩ := actual_matching_background_family
    hΩ hb hgraph hholder hα hα1 hJ hk₀ hk (by linarith) hK hsub hρ hinside hsep
  obtain ⟨PI,C,hPI,hC,hinverse⟩ := actual_matching_inverse_all_conclusions
    hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ2 hnear hcut3
  refine ⟨ρ,χ,H,Cg,PB+PI,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hcut2,hnear,
    hinside,hsep,hH,hCg,by positivity,hC,?_⟩
  intro p hp
  obtain ⟨d,hdp,hdk,hdx,htube⟩ := hbackground p (by linarith)
  obtain ⟨S,hSc,hS⟩ := hinverse p (by linarith) d hdp hdk hdx (fun t => (htube t).le)
  exact ⟨d,hdp,hdk,hdx,htube,S,hSc,hS⟩

end PlanarArxiv.Construction
