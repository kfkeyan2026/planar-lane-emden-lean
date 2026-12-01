import PaperActualProjectedPotentialC1
import PaperContinuousDirichletRegularity
import LinearPoissonC1Regularity
import LinearTestingWeightSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower.Residual RadialPower.Geometric RadialPower.ProjectedLinear
open RadialPower.ProjectionWeak RadialPower.ProjectionCell
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual projected-kernel weak solutions have true C1 boundary traces,
interior C2 regularity and the literal pointwise linearized equations.
The potentials and all multiplier weights are the manuscript's actual ones. -/
theorem actual_projected_kernel_classical {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (hp2 : 2<p) (hq2 : 2<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → V → ℝ)
    (hspec : ∀ i,
      IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z i x) 0)^p)
        (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
      IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
        (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
      ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
      ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω) ∧
      EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (fun _ => 0) (frontier Ω) ∧
      EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (fun _ => 0) (frontier Ω))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1)
    (c : Fin n×Fin 2 → ℝ) {u v : V → ℝ}
    (hu : IsH01Poisson Ω (fun x =>
      projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x*v x+
        matchedMultiplierSource χ p κ ξ z c x) u)
    (hv : IsH01Poisson Ω (fun x =>
      projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x*u x+
        matchedMultiplierSource χ p κ ξ z c x) v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω)) :
    ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
    EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
    ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 2 v Ω ∧
      ∀x∈Ω,-Laplacian.laplacian u x=
        projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x*v x+
          matchedMultiplierSource χ p κ ξ z c x ∧
        -Laplacian.laplacian v x=
        projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x*u x+
          matchedMultiplierSource χ p κ ξ z c x := by
  obtain ⟨hA,hB⟩ := actual_projected_potentials_contDiff_one
    hΩ hΩb hgraph p κ hp hq hp2 hq2 ξ z RU RV hspec
  have hQ := matchedMultiplierSource_contDiff hχ hnear p κ ξ z c
  obtain ⟨hu1,huz⟩ := continuous_forcing_weak_solution_C1 hΩ hΩb hgraph
    ((hA.continuousOn.mul hvc).add hQ.continuous.continuousOn) hu huc
  obtain ⟨hv1,hvz⟩ := continuous_forcing_weak_solution_C1 hΩ hΩb hgraph
    ((hB.continuousOn.mul huc).add hQ.continuous.continuousOn) hv hvc
  have hh := coupled_C1_poisson_interior_classical hΩ hΩb hu hv
    (hu1.mono subset_closure) (hv1.mono subset_closure)
    (hA.mono subset_closure) (hB.mono subset_closure) hQ.contDiffOn hQ.contDiffOn
  exact ⟨hu1,hv1,huz,hvz,hh⟩


/-- The same original-domain regularity for the inhomogeneous system.
Only the forcing is assumed C1 in the interior; closed-domain derivatives of
the unknowns are consequences of the actual weak equations. -/
theorem actual_projected_system_classical {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (hp2 : 2<p) (hq2 : 2<κ*p)
    (ξ : Fin n→V) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→V→ℝ)
    (hspec : ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV)
    {χ : ℝ→ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1)
    (c : Fin n×Fin 2→ℝ) {u v f g : V→ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hf1 : ContDiffOn ℝ 1 f Ω) (hg1 : ContDiffOn ℝ 1 g Ω)
    (hu : IsH01Poisson Ω (fun x =>
      projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
        (f x+matchedMultiplierSource χ p κ ξ z c x)) u)
    (hv : IsH01Poisson Ω (fun x =>
      projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
        (g x+matchedMultiplierSource χ p κ ξ z c x)) v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω)) :
    ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
    EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
    ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 2 v Ω ∧
      ∀ x∈Ω,-Laplacian.laplacian u x=
        projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
          (f x+matchedMultiplierSource χ p κ ξ z c x) ∧
        -Laplacian.laplacian v x=
        projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
          (g x+matchedMultiplierSource χ p κ ξ z c x) := by
  obtain ⟨hA,hB⟩ := actual_projected_potentials_contDiff_one
    hΩ hb hgraph p κ hp hq hp2 hq2 ξ z RU RV hspec
  have hQ := matchedMultiplierSource_contDiff hχ hnear p κ ξ z c
  obtain ⟨hu1,huz⟩ := continuous_forcing_weak_solution_C1 hΩ hb hgraph
    ((hA.continuousOn.mul hvc).add (hf.add hQ.continuous.continuousOn)) hu huc
  obtain ⟨hv1,hvz⟩ := continuous_forcing_weak_solution_C1 hΩ hb hgraph
    ((hB.continuousOn.mul huc).add (hg.add hQ.continuous.continuousOn)) hv hvc
  have hh := coupled_C1_poisson_interior_classical hΩ hb hu hv
    (hu1.mono subset_closure) (hv1.mono subset_closure)
    (hA.mono subset_closure) (hB.mono subset_closure)
    (hf1.add hQ.contDiffOn) (hg1.add hQ.contDiffOn)
  exact ⟨hu1,hv1,huz,hvz,hh⟩

end PlanarArxiv.Construction
