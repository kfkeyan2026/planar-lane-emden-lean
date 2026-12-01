import PaperGeometricComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Metric
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Geometric RadialPower.Matching RadialPower.ProjectionCell RadialPower.ProjectionWeak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Lemma 3.12 under only the original boundary and compact configuration
assumptions. The shooting interval, decay exponent and one separated core
radius are constructed before p and the ratio parameter. The matching branch,
actual H01 projections, centered geometric errors and spatial derivative
bounds are all conclusions, not additional inputs. -/
theorem lemma_3_12 {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {α : ℝ≥0} (hholder : ∀ x ∈ frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    let hgraph := fun x hx => (hholder x hx).to_C2
    ∃ m l u ρ : ℝ, 2 < m ∧ ExpansionParameterInterval k₀ k₁ m l u ∧
      0 < ρ ∧ (∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) ∧
      (∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
    ∃(U : Set (Fin n→Plane)) (P C : ℝ), IsOpen U ∧ K⊆U ∧ 0<P ∧ 0<C ∧
      ∀p κ : ℝ, P≤p → κ∈Icc k₀ k₁ → 2<p ∧ 2<κ*p ∧
      ∀hp : 1<p, ∀hq : 1<κ*p,
      ∃z : (Fin n→Plane)→(Fin n→ℝ×ℝ), ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U, matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
          (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hΩb hgraph)
            (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ‖<1) ∧
        ∀ξ∈K, ∃RU RV : Fin n→Plane→ℝ,
          (∀i, IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ (z ξ) i x) 0)^p)
            (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) ∧
            IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ (z ξ) i x) 0)^(κ*p))
            (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) ∧
            ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (closure Ω) ∧
            ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (closure Ω) ∧
            EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (fun _=>0) (frontier Ω) ∧
            EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (fun _=>0) (frontier Ω)) ∧
          ∀i : Fin n,
            actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i (ξ i)=0 ∧
            actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i (ξ i)=0 ∧
            ∀x∈ball (ξ i) (3*ρ),
              ContDiffAt ℝ 1 (actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i) x ∧
              ContDiffAt ℝ 1 (actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i) x ∧
              |actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i x|+
                |actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i x|≤C*‖x-ξ i‖ ∧
              ‖gradient (actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i) x‖+
                ‖gradient (actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i) x‖≤C ∧
              (∑j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU j x)=
                matchedCellU p κ hp hq ξ (z ξ) i x+
                  (amplitudeU p (κ*p) (p*concentrationRate κ+(z ξ i).1)/(κ*p))*
                    actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i x+
                  localRemainderU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i x ∧
              (∑j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV j x)=
                matchedCellV p κ hp hq ξ (z ξ) i x+
                  (amplitudeV p (κ*p) (p*concentrationRate κ+(z ξ i).1)/p)*
                    actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i x+
                  localRemainderV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i x ∧
              |localRemainderU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i x|+
                |localRemainderV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i x|≤
                  C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  dsimp only
  obtain ⟨m,l,u,hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨ρ,hρ,hinside,hsep⟩ := compact_configuration_radius hΩ hK hsub
  exact ⟨m,l,u,ρ,hm,hJ,hρ,hinside,hsep,
    actual_full_local_geometric_errors hΩ hΩb (fun x hx => (hholder x hx).to_C2)
      hholder hα hα1 hJ hk₀ hk hm hK hsub hρ hinside hsep⟩

end PlanarArxiv.Construction
