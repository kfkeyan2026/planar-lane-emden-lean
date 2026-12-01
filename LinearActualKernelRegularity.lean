import LinearProjectedPotentialC1
import LinearTestingWeightSmooth
import LinearPoissonC1Regularity
import SignedGreenBoundedDirichletC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.ProjectedLinear
open Residual Geometric ProjectionWeak SignedGreen ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The genuine bounded-forcing Dirichlet theorem gives C1 for an already
continuous weak solution; boundedness follows from compactness, not a premise. -/
theorem continuous_forcing_weak_solution_C1 {Ω : Set V}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {f u : V → ℝ} (hf : ContinuousOn f (closure Ω))
    (hu : IsH01Poisson Ω f u) (huc : ContinuousOn u (closure Ω)) :
    ContDiffOn ℝ 1 u (closure Ω) ∧ EqOn u (fun _=>0) (frontier Ω) := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  obtain ⟨_,_,hmain⟩ := bounded_forcing_existing_solution_C1 hΩ hb hgraph
  have hbnd : ∀ᵐ x ∂volume.restrict Ω, |f x|≤|M| := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact (hM x (subset_closure hx)).trans (le_abs_self M)
  have hh := hmain f ((hf.mono subset_closure).aestronglyMeasurable hΩ.measurableSet)
    |M| (abs_nonneg M) hbnd u hu huc
  exact ⟨hh.1,hh.2.1⟩

def matchedMultiplierSource {n : ℕ} (χ : ℝ → ℝ) (p κ : ℝ)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (c : Fin n×Fin 2 → ℝ) (x : V) : ℝ :=
  ∑ ij, c ij * translationTestingWeight χ
    (Real.exp (-(p*concentrationRate κ+(z ij.1).1))) (ξ ij.1) ij.2 x

theorem matchedMultiplierSource_contDiff {n : ℕ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1)
    (p κ : ℝ) (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (c : Fin n×Fin 2 → ℝ) :
    ContDiff ℝ 1 (matchedMultiplierSource χ p κ ξ z c) := by
  exact ContDiff.sum (fun ij _ => (contDiff_const (c:=c ij)).mul
    (translationTestingWeight_contDiff hχ hnear _ _ _))

/-- Actual projected-kernel weak solutions have true C1 boundary traces,
interior C2 regularity and the literal pointwise linearized equations.
The potentials and all multiplier weights are the manuscript's actual ones. -/
theorem actual_projected_kernel_classical {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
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

end RadialPower.ProjectedLinear
