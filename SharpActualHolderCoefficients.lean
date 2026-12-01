import SharpActualHolderForcing
import SharpHolderLinearComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BoundedContinuousFunction
namespace RadialPower.SharpSchauder
open LinearInverse NonlinearFixedPoint Residual ProjectedLinear Geometric Matching MatchingGreen
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A Holder function on a genuine compact set has a finite usual Holder
gauge. The represented function is unchanged pointwise. -/
theorem compact_holder_isBoundedHolder {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α)
    (hf : HolderOnWith K α f S) :
    IsBoundedHolder α (fun x : S => f x) := by
  obtain ⟨B,hB⟩ := exists_norm_bound_of_continuousOn_isCompact hS (hf.continuousOn hα)
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ne_top_of_le_ne_top (show (B : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)
    rw [eSupNormOn_le]
    intro x _
    exact (ENNReal.ofReal_le_ofReal (hB x x.2)).trans_eq ENNReal.ofReal_coe_nnreal
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hf.holderWith.eHolderNorm_le

def compactHolderRestriction {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α)
    (hf : HolderOnWith K α f S) :
    BoundedHolderSpace (X := S) (F := ℝ) α :=
  ⟨fun x => f x, compact_holder_isBoundedHolder hS hα hf⟩

@[simp] theorem compactHolderRestriction_apply {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α)
    (hf : HolderOnWith K α f S) (x : S) :
    compactHolderRestriction hS hα hf x = f x := rfl

/-- The coefficients of the original sharp operator are actual elements of
the usual closed-domain Holder space, at the same nonlinear correction.
No coefficient Holder regularity is assumed. -/
theorem actual_sharp_holder_coefficients
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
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

end RadialPower.SharpSchauder
