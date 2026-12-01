import TransportMatchedCellJointC1
import TransportCompactBCFLocalC1
import NonlinearClosedBackground
import NonlinearBCFComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace RadialPower.TransportCorrection
open Matching Geometric Residual ProjectedLinear NonlinearFixedPoint
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite sums of raw positive-power sources, in the original
closure supremum norm, with a common power threshold. -/
theorem actual_raw_sources_bcf_contDiffOn
    {n : ℕ} {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁,
    ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
    ∀ U : Set (Fin n → Plane), IsOpen U →
    ∀ z : (Fin n → Plane) → Fin n → ℝ × ℝ,
    ContDiffOn ℝ 1 z U →
    (∀ ξ ∈ U, ∀ j, physicalMatchingS p κ z j ξ ∈ Icc l u) →
    ∃ FU FV : (Fin n → Plane) → closure Ω →ᵇ ℝ,
      ContDiffOn ℝ 1 FU U ∧ ContDiffOn ℝ 1 FV U ∧
      (∀ ξ (x : closure Ω), FU ξ x = ∑ j, (max (matchedCellV p κ hp hq ξ (z ξ) j x) 0)^p) ∧
      (∀ ξ (x : closure Ω), FV ξ x = ∑ j, (max (matchedCellU p κ hp hq ξ (z ξ) j x) 0)^(κ*p)) := by
  obtain ⟨P,hP,hcell⟩ := actual_matched_cell_joint_contDiffAt hJ hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq U hU z hz hs
  let fU (ξ : Fin n → Plane) (x : Plane) :=
    ∑ j, (max (matchedCellV p κ hp hq ξ (z ξ) j x) 0)^p
  let fV (ξ : Fin n → Plane) (x : Plane) :=
    ∑ j, (max (matchedCellU p κ hp hq ξ (z ξ) j x) 0)^(κ*p)
  have hfU (ξ : Fin n → Plane) : Continuous (fU ξ) :=
    continuous_finsetSum _ (fun j _ =>
      ((matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).2.continuous.max
        continuous_const).rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le))
  have hfV (ξ : Fin n → Plane) : Continuous (fV ξ) :=
    continuous_finsetSum _ (fun j _ =>
      ((matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).1.continuous.max
        continuous_const).rpow_const (fun _ => Or.inr (zero_lt_one.trans hq).le))
  let FU (ξ : Fin n → Plane) : closure Ω →ᵇ ℝ :=
    closedContinuousDatum hb (fU ξ) (hfU ξ).continuousOn
  let FV (ξ : Fin n → Plane) : closure Ω →ᵇ ℝ :=
    closedContinuousDatum hb (fV ξ) (hfV ξ).continuousOn
  have hcu (j : Fin n) : ContDiffOn ℝ 1
      (fun w : (Fin n → Plane) × Plane => matchedCellU p κ hp hq w.1 (z w.1) j w.2)
      (U ×ˢ univ) := by
    intro w hw
    exact (hcell p hpP κ hκ hp hq n z w.1
      ((hz w.1 hw.1).contDiffAt (hU.mem_nhds hw.1)) j (hs w.1 hw.1 j) w.2).1.contDiffWithinAt
  have hcv (j : Fin n) : ContDiffOn ℝ 1
      (fun w : (Fin n → Plane) × Plane => matchedCellV p κ hp hq w.1 (z w.1) j w.2)
      (U ×ˢ univ) := by
    intro w hw
    exact (hcell p hpP κ hκ hp hq n z w.1
      ((hz w.1 hw.1).contDiffAt (hU.mem_nhds hw.1)) j (hs w.1 hw.1 j) w.2).2.contDiffWithinAt
  have hsu : ContDiffOn ℝ 1 (fun w : (Fin n → Plane) × Plane => fU w.1 w.2) (U ×ˢ univ) :=
    ContDiffOn.sum (fun j _ => (max_rpow_contDiff_one hp).comp_contDiffOn (hcv j))
  have hsv : ContDiffOn ℝ 1 (fun w : (Fin n → Plane) × Plane => fV w.1 w.2) (U ×ˢ univ) :=
    ContDiffOn.sum (fun j _ => (max_rpow_contDiff_one hq).comp_contDiffOn (hcu j))
  refine ⟨FU,FV,?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro ξ hξ
    exact (compact_fiber_bcf_contDiffAt hb.isCompact_closure hU _ hsu FU
      (fun _ _ => rfl) hξ).contDiffWithinAt
  · intro ξ hξ
    exact (compact_fiber_bcf_contDiffAt hb.isCompact_closure hU _ hsv FV
      (fun _ _ => rfl) hξ).contDiffWithinAt

end RadialPower.TransportCorrection
