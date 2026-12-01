import SharpActualHolderCoefficients
import PaperSharpActualHolderForcing
import SharpHolderLinearComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.SharpSchauder
open LinearInverse NonlinearFixedPoint Residual ProjectedLinear Geometric Matching MatchingGreen
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The coefficients of the original sharp operator are actual elements of
the usual closed-domain Holder space, at the same nonlinear correction.
No coefficient Holder regularity is assumed. -/
theorem actual_sharp_holder_coefficients
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} {η C : ℝ} (a : ActualNonlinearCorrection d χ η C)
    (z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (hzφ : EqOn (closedDatumExtension z.1) a.φ (closure Ω))
    (hzψ : EqOn (closedDatumExtension z.2) a.ψ (closure Ω))
    (hp : 2 < d.p) (hq : 2 < d.κ*d.p)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ aH bH : BoundedHolderSpace (X := closure Ω) (F := ℝ) α,
      ∃ qH : (Fin N × Fin 2) → BoundedHolderSpace (X := closure Ω) (F := ℝ) α,
      (∀ x : closure Ω, aH x = d.sharpPotentialU z x) ∧
      (∀ x : closure Ω, bH x = d.sharpPotentialV z x) ∧
      (∀ j (x : closure Ω), qH j x = d.testingWeight χ j x) := by
  classical
  obtain ⟨Ka,Kb,hKa,hKb⟩ :=
    actual_correction_sharp_potentials_holder d a z hzφ hzψ hp hq hα hα1
  have hQ (j : Fin N × Fin 2) :
      ∃ KQ : ℝ≥0, HolderOnWith KQ α (d.testingWeight χ j) (closure Ω) :=
    contDiff_holderOn_compact hb.isCompact_closure
      (translationTestingWeight_contDiff hχ hnear _ _ _) hα1.le
  choose KQ hKQ using hQ
  exact ⟨compactHolderRestriction hb.isCompact_closure hα hKa,
    compactHolderRestriction hb.isCompact_closure hα hKb,
    fun j => compactHolderRestriction hb.isCompact_closure hα (hKQ j),
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end PlanarArxiv.Construction
