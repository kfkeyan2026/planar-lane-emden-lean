import TransportCompactBCFLocalC1
import LinearDirichletOperator
import NonlinearClosedBackground
import NonlinearBCFComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace RadialPower.TransportCorrection
open Matching MatchingGreen Geometric Residual LinearInverse ProjectedLinear
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Fixed Dirichlet inversion upgrades genuine joint C1 of the literal
cell sources to supremum-norm C1 of the same projected sums. Harmonic
remainder choices need no parameter regularity assumption. -/
theorem projected_background_C1_of_joint_cells
    {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {U : Set (Fin n → Plane)} (hU : IsOpen U)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (z : (Fin n → Plane) → Fin n → ℝ × ℝ)
    (RU RV : (Fin n → Plane) → Fin n → Plane → ℝ)
    (hspec : ∀ ξ ∈ U, ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ))
    (hc : ∀ j,
      ContDiffOn ℝ 1 (fun w : (Fin n → Plane) × Plane =>
        matchedCellU p κ hp hq w.1 (z w.1) j w.2) (U ×ˢ univ) ∧
      ContDiffOn ℝ 1 (fun w : (Fin n → Plane) × Plane =>
        matchedCellV p κ hp hq w.1 (z w.1) j w.2) (U ×ˢ univ)) :
    ∃ BU BV : (Fin n → Plane) → closure Ω →ᵇ ℝ,
      ContDiffOn ℝ 1 BU U ∧ ContDiffOn ℝ 1 BV U ∧
      ∀ ξ ∈ U, ∀ x : closure Ω,
        BU ξ x = ∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) j x ∧
        BV ξ x = ∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ) j x := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let fU (ξ : Fin n → Plane) (j : Fin n) (x : Plane) :=
    (max (matchedCellV p κ hp hq ξ (z ξ) j x) 0)^p
  let fV (ξ : Fin n → Plane) (j : Fin n) (x : Plane) :=
    (max (matchedCellU p κ hp hq ξ (z ξ) j x) 0)^(κ*p)
  have hfU (ξ : Fin n → Plane) (j : Fin n) : Continuous (fU ξ j) :=
    (((matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).2.continuous.max
      continuous_const).rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le))
  have hfV (ξ : Fin n → Plane) (j : Fin n) : Continuous (fV ξ j) :=
    (((matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).1.continuous.max
      continuous_const).rpow_const (fun _ => Or.inr (zero_lt_one.trans hq).le))
  let FU (j : Fin n) (ξ : Fin n → Plane) : closure Ω →ᵇ ℝ :=
    closedContinuousDatum hb (fU ξ j) (hfU ξ j).continuousOn
  let FV (j : Fin n) (ξ : Fin n → Plane) : closure Ω →ᵇ ℝ :=
    closedContinuousDatum hb (fV ξ j) (hfV ξ j).continuousOn
  have hFU (j : Fin n) : ContDiffOn ℝ 1 (FU j) U := by
    intro ξ hξ
    exact (compact_fiber_bcf_contDiffAt hb.isCompact_closure hU
      (fun w => fU w.1 j w.2)
      ((max_rpow_contDiff_one hp).comp_contDiffOn (hc j).2)
      (FU j) (fun _ _ => rfl) hξ).contDiffWithinAt
  have hFV (j : Fin n) : ContDiffOn ℝ 1 (FV j) U := by
    intro ξ hξ
    exact (compact_fiber_bcf_contDiffAt hb.isCompact_closure hU
      (fun w => fV w.1 j w.2)
      ((max_rpow_contDiff_one hq).comp_contDiffOn (hc j).1)
      (FV j) (fun _ _ => rfl) hξ).contDiffWithinAt
  obtain ⟨G,_hGc,C,_hC,hG⟩ := exists_compact_dirichlet_operator hΩ hb hgraph
  let BU : (Fin n → Plane) → closure Ω →ᵇ ℝ := fun ξ => ∑ j, G (FU j ξ)
  let BV : (Fin n → Plane) → closure Ω →ᵇ ℝ := fun ξ => ∑ j, G (FV j ξ)
  refine ⟨BU,BV,?_,?_,?_⟩
  · exact ContDiffOn.sum (fun j _ => G.contDiff.comp_contDiffOn (hFU j))
  · exact ContDiffOn.sum (fun j _ => G.contDiff.comp_contDiffOn (hFV j))
  · intro ξ hξ x
    constructor
    · change (∑ j, G (FU j ξ)) x = _
      rw [BoundedContinuousFunction.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨P,_hPC,_hP,_hz,_he,_hb,huniq⟩ := hG (FU j ξ)
      exact (huniq (fU ξ j)
        (matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) j)
        (fun y hy => (closedDatumExtension_apply (FU j ξ) y (subset_closure hy)).symm)
        (hspec ξ hξ j).1 (hspec ξ hξ j).2.2.1.continuousOn x).symm
    · change (∑ j, G (FV j ξ)) x = _
      rw [BoundedContinuousFunction.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨P,_hPC,_hP,_hz,_he,_hb,huniq⟩ := hG (FV j ξ)
      exact (huniq (fV ξ j)
        (matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ) j)
        (fun y hy => (closedDatumExtension_apply (FV j ξ) y (subset_closure hy)).symm)
        (hspec ξ hξ j).2.1 (hspec ξ hξ j).2.2.2.1.continuousOn x).symm

end RadialPower.TransportCorrection
