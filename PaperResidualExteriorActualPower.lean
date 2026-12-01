import PaperResidualExteriorUniform
import ResidualExteriorPowerBound
import PaperConstructionPotentials

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open scoped NNReal
open Set Metric
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual projected powers and actual linearized potentials are smaller
than epsilon^M by the explicit additional factor exp(-p), uniformly in all
parameters and for the same classical representatives of the projections. -/
theorem uniform_actual_exterior_powers_potentials {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ E M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hm : 2 < m) (hρ : 0<ρ) (hE : 0≤E) (hM : 0≤M)
    {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K, ∀ i, ball (ξ i) (4*ρ)⊆Ω) :
    ∃ P : ℝ, 0<P ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      2<p ∧ 2<κ*p ∧ ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∀ ξ∈K, ∀ z : Fin n→ℝ×ℝ, ∀ RU RV : Fin n→Plane→ℝ,
      (∀ i, |(z i).1|≤E ∧ |(z i).2|≤E) →
      (∀ i,
        IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ z i x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
        IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (fun _=>0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (fun _=>0) (frontier Ω)) →
      ∀ x∈closure Ω, (∀ i, ρ≤‖x-ξ i‖) →
        0≤projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x ∧
        0≤projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x ∧
        |(∑i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x)^p|+
          |(∑i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x)^(κ*p)|≤
            (Real.exp (-(p*concentrationRate κ)))^M*Real.exp (-p) ∧
        projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
          projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x≤
            (Real.exp (-(p*concentrationRate κ)))^M*Real.exp (-p) := by
  obtain ⟨P₀,C,hP₀,hC,hbase⟩ := uniform_actual_projected_sums_exterior
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE hK hinside
  obtain ⟨P₁,hP₁,hpower⟩ := uniform_small_pair_powers_potentials hC.le hk₀ hM
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p κ hp hκ
  have hb := hbase p κ ((le_max_left _ _).trans hp) hκ
  have ht := hpower p κ ((le_max_right _ _).trans hp) hκ
  refine ⟨hb.1,hb.2.1,?_⟩
  intro hpp hqp ξ hξ z RU RV hz hspec x hx hd
  obtain ⟨hU,hV,hUV⟩ := hb.2.2 hpp hqp ξ hξ z RU RV hz hspec x hx hd
  rw [abs_of_nonneg hU,abs_of_nonneg hV] at hUV
  have hpow := ht.2.2 _ _ hU hV hUV
  have hVp := Real.rpow_nonneg hV p
  have hUq := Real.rpow_nonneg hU (κ*p)
  refine ⟨mul_nonneg (by linarith) (Real.rpow_nonneg hV _),
    mul_nonneg (by linarith) (Real.rpow_nonneg hU _),?_,hpow.2.2.2⟩
  rw [abs_of_nonneg hVp,abs_of_nonneg hUq]
  exact hpow.2.2.1

end PlanarArxiv.Construction
