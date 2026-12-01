import CorrectionActualFamilyGerm
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperCorrectionCanonicalProjectionIdentity
import PaperCorrectionActualFamilyParameterPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Literal data on the closed physical domain for a fixed canonical
matching and projection family. The four values are ordered as in the
ordinary-parameter residual identity. -/
def CanonicalBCFData {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p) (χ : ℝ → ℝ)
    (Zm : (Fin N → E) → Fin N → ℝ×ℝ)
    (RU RV : (Fin N → E) → Fin N → E → ℝ)
    (B : (Fin N → E) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Q : (Fin N → E) → (Fin N × Fin 2) → closure Ω →ᵇ ℝ)
    (SU SV : (Fin N → E) → closure Ω →ᵇ ℝ) (ξ : Fin N → E) : Prop :=
  ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (Zm ξ) (RU ξ) (RV ξ) ∧
  (∀ x : closure Ω,
    SU ξ x = ∑ j, (max (matchedCellV p κ hp hq ξ (Zm ξ) j x) 0)^p ∧
    SV ξ x = ∑ j, (max (matchedCellU p κ hp hq ξ (Zm ξ) j x) 0)^(κ*p) ∧
    (B ξ).1 x = ∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq ξ (Zm ξ) (RU ξ) j x ∧
    (B ξ).2 x = ∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq ξ (Zm ξ) (RV ξ) j x) ∧
  ∀ i (x : closure Ω), Q ξ i x = translationTestingWeight χ
    (Real.exp (-physicalMatchingL p κ Zm i.1 ξ)) (ξ i.1) i.2 x

/-- Full-neighborhood identification with the canonical matching and
projection branch. The donor family may have a different geometric
radius or record configuration set. Equality on the entire donor set,
followed by membership in its interior, is essential here. -/
theorem actual_family_canonical_data_germ {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m p κ : ℝ} {K Krecord U : Set (Fin N → E)}
    (hp : 1 < p) (hq : 1 < κ*p) (χ : ℝ → ℝ)
    (d : K → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m Krecord)
    (hdp : ∀ ξ, (d ξ).p=p) (hdk : ∀ ξ, (d ξ).κ=κ)
    (hdx : ∀ ξ, (d ξ).ξ=ξ)
    (htube : ∀ ξ, ‖(d ξ).z-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ‖ ≤ 1)
    (B : (Fin N → E) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Q : (Fin N → E) → (Fin N × Fin 2) → closure Ω →ᵇ ℝ)
    (SU SV : (Fin N → E) → closure Ω →ᵇ ℝ)
    (hvalues : ∀ ξ : K,
      B ξ=((d ξ).closedU,(d ξ).closedV) ∧
      (∀ i (x : closure Ω), Q ξ i x=(d ξ).testingWeight χ i x) ∧
      (∀ x : closure Ω, SU ξ x=∑ j,
        (max (matchedCellV (d ξ).p (d ξ).κ (d ξ).hp (d ξ).hq (d ξ).ξ (d ξ).z j x) 0)^(d ξ).p) ∧
      (∀ x : closure Ω, SV ξ x=∑ j,
        (max (matchedCellU (d ξ).p (d ξ).κ (d ξ).hp (d ξ).hq (d ξ).ξ (d ξ).z j x) 0)^((d ξ).κ*(d ξ).p)))
    (Zm : (Fin N → E) → Fin N → ℝ×ℝ)
    (RU RV : (Fin N → E) → Fin N → E → ℝ)
    (hU : IsOpen U)
    (hunique : ∀ ξ ∈ U, ∀ y : Fin N → ℝ×ℝ,
      ‖y-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ‖ ≤ 1 →
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ y=0 → y=Zm ξ)
    (hspec : ∀ ξ ∈ U, ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (Zm ξ) (RU ξ) (RV ξ))
    {ξ : Fin N → E} (hξK : ξ ∈ interior K) (hξU : ξ ∈ U) :
    ∀ᶠ β in 𝓝 ξ, CanonicalBCFData hΩ hb hgraph p κ hp hq χ Zm RU RV B Q SU SV β := by
  filter_upwards [isOpen_interior.mem_nhds hξK,hU.mem_nhds hξU] with β hβK hβU
  let βK : K := ⟨β,interior_subset hβK⟩
  obtain ⟨hz,hprojU,hprojV⟩ := actual_canonical_projection_identity (d βK)
    (Zm β) (RU β) (RV β)
    (by simpa only [hdk,hdx] using htube βK)
    (by simpa only [hdp,hdk,hdx] using hunique β hβU)
    (by simpa only [hdp,hdk,hdx] using hspec β hβU)
  refine ⟨hspec β hβU,?_,?_⟩
  · intro x
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [hdp,hdk,hdx,hz] using (hvalues βK).2.2.1 x
    · simpa only [hdp,hdk,hdx,hz] using (hvalues βK).2.2.2 x
    · rw [(hvalues βK).1]
      simpa only [hdp,hdk,hdx,ActualLinearBackground.closedU,
        closedContinuousDatum_apply,βK] using hprojU x.property
    · rw [(hvalues βK).1]
      simpa only [hdp,hdk,hdx,ActualLinearBackground.closedV,
        closedContinuousDatum_apply,βK] using hprojV x.property
  · intro i x
    rw [(hvalues βK).2.1]
    simp only [ActualLinearBackground.testingWeight,physicalMatchingL,hdp,hdk,hdx,hz,βK]

/-- A genuine neighborhood identity restricts to every continuous
parameter curve through the base configuration, including coordinate
lines and curves with the same first jet. -/
theorem canonical_bcf_data_germ_along_curve {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {p κ : ℝ} {hp : 1 < p} {hq : 1 < κ*p} {χ : ℝ → ℝ}
    {Zm : (Fin N → E) → Fin N → ℝ×ℝ}
    {RU RV : (Fin N → E) → Fin N → E → ℝ}
    {B : (Fin N → E) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)}
    {Q : (Fin N → E) → (Fin N × Fin 2) → closure Ω →ᵇ ℝ}
    {SU SV : (Fin N → E) → closure Ω →ᵇ ℝ} {ξ : Fin N → E}
    (h : ∀ᶠ β in 𝓝 ξ, CanonicalBCFData hΩ hb hgraph p κ hp hq χ Zm RU RV B Q SU SV β)
    {X : ℝ → Fin N → E} (hX : ContinuousAt X 0) (hX₀ : X 0=ξ) :
    ∀ᶠ t in 𝓝 (0:ℝ), CanonicalBCFData hΩ hb hgraph p κ hp hq χ Zm RU RV B Q SU SV (X t) := by
  exact hX.tendsto.eventually (by simpa only [hX₀] using h)

end PlanarArxiv.Construction
