import TransportExteriorSource
import PaperResidualExteriorUniform
import PaperTransportActualSourceIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual exterior projected powers have small genuine transport
derivatives. Their nonnegativity and C/p values follow from the same actual
Poisson projections; only the separately proved projection velocity is used. -/
theorem uniform_actual_exterior_power_transport {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ E V η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hρ : 0<ρ) (hE : 0≤E) (hV : 0≤V) (hη : 0≤η)
    {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃ P : ℝ,0<P ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
    ∀ hp : 1<p,∀ hq : 1<κ*p,
    ∀ ξ : ℝ→Fin n→Plane,∀ z : ℝ→Fin n→ℝ×ℝ,
    ∀ RU RV : ℝ→Fin n→Plane→ℝ,∀ X : ℝ→Plane,
    ξ 0∈K → X 0∈closure Ω → (∀i,ρ≤‖X 0-ξ 0 i‖) →
    (∀i,|(z 0 i).1|≤E ∧ |(z 0 i).2|≤E) →
    ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ 0) (z 0) (RU 0) (RV 0) →
    let U := fun t => ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X t)
    let W := fun t => ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X t)
    HasDerivAt U (deriv U 0) 0 → HasDerivAt W (deriv W 0) 0 →
    |deriv U 0|+|deriv W 0|≤V/p →
    |deriv (fun t=>(W t)^p) 0|+|deriv (fun t=>(U t)^(κ*p)) 0|≤
      V*(Real.exp (-(p*concentrationRate κ)))^η/p := by
  obtain ⟨P₀,C,hP₀,hC,hvalue⟩ := uniform_actual_projected_sums_exterior
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hE hK hinside
  obtain ⟨P₁,_hP₁,hpower⟩ := uniform_small_pair_power_derivatives (k₁:=k₁) hC.le hk₀ hη hV
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p κ hpP hκ hp hq ξ z RU RV X hξ hx hfar hz hspec
  dsimp only
  intro hU hW hv
  have hh := (hvalue p κ ((le_max_left _ _).trans hpP) hκ).2.2 hp hq
    (ξ 0) hξ (z 0) (RU 0) (RV 0) hz hspec (X 0) hx hfar
  have hsmall := hh.2.2
  rw [abs_of_nonneg hh.1,abs_of_nonneg hh.2.1] at hsmall
  exact (hpower p κ ((le_max_right _ _).trans hpP) hκ).2.2 _ _ 0 _ _ hU hW
    hh.1 hh.2.1 hsmall
    (by linarith [abs_nonneg (deriv (fun t => ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RV t) j (X t)) 0)])
    (by linarith [abs_nonneg (deriv (fun t => ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) j (X t)) 0)])

end PlanarArxiv.Construction
