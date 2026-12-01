import PaperResidualExteriorActualPower

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open Geometric ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual potential remainder on the closed exterior, extended by
zero outside the original closed domain. On that closure this is exactly
the exterior indicator times the original pair of linearized potentials. -/
def projectedExteriorRemainder {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ ρ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ) (x : Plane) : ℝ := by
  classical
  exact if x∈closure Ω ∧ ∀ i, ρ≤‖x-ξ i‖ then
    projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
      projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x else 0

theorem projectedExteriorRemainder_eq_on_closure {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ ρ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ)
    {x : Plane} (hx : x∈closure Ω) :
    projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV x =
      if ∀ i, ρ≤‖x-ξ i‖ then
        projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
          projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x else 0 := by
  classical
  simp only [projectedExteriorRemainder,hx,true_and]

private theorem isClosed_exterior {n : ℕ} (Ω : Set Plane) (ρ : ℝ) (ξ : Fin n→Plane) :
    IsClosed {x | x∈closure Ω ∧ ∀ i, ρ≤‖x-ξ i‖} := by
  have hi : IsClosed (⋂ i, {x : Plane | ρ≤‖x-ξ i‖}) :=
    isClosed_iInter fun _ => isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
  convert! (isClosed_closure : IsClosed (closure Ω)).inter hi using 1
  ext x
  simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]

/-- The topological support is genuinely separated from all smaller core
balls; this is stronger than just setting values to zero at their centres. -/
theorem projectedExteriorRemainder_tsupport_subset {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ ρ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ) :
    tsupport (projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV) ⊆
      {x | x∈closure Ω ∧ ∀ i, ρ≤‖x-ξ i‖} := by
  classical
  apply closure_minimal ?_ (isClosed_exterior Ω ρ ξ)
  intro x hx
  by_contra h
  change ¬ (x∈closure Ω ∧ ∀ i, ρ≤‖x-ξ i‖) at h
  exact hx (by simp only [projectedExteriorRemainder,if_neg h])

theorem projectedExteriorRemainder_smaller_core_disjoint {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) {ρ : ℝ} (hρ : 0<ρ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ) (i : Fin n) :
    Disjoint (tsupport (projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV))
      (closedBall (ξ i) (ρ/2)) := by
  apply Set.disjoint_left.mpr
  intro x hx hb
  have hh := (projectedExteriorRemainder_tsupport_subset hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV hx).2 i
  have hd : ‖x-ξ i‖≤ρ/2 := by simpa only [mem_closedBall,dist_eq_norm] using hb
  linarith

theorem projectedExteriorRemainder_measurable {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ ρ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ)
    (hPU : ∀ i, ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω))
    (hPV : ∀ i, ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω)) :
    Measurable (projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV) := by
  classical
  have hU := continuousOn_finsetSum Finset.univ (fun i _ => (hPU i).continuousOn)
  have hV := continuousOn_finsetSum Finset.univ (fun i _ => (hPV i).continuousOn)
  have hc : ContinuousOn (fun x =>
      projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
      projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x) (closure Ω) :=
    ((hV.rpow_const (fun _ _ => Or.inr (by linarith))).const_mul p).add
      ((hU.rpow_const (fun _ _ => Or.inr (by linarith))).const_mul (κ*p))
  let S : Set Plane := {x | x∈closure Ω ∧ ∀ i, ρ≤‖x-ξ i‖}
  have hm : Measurable (S.piecewise
      (fun x => projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
        projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x) (fun _=>0)) :=
    (hc.mono (fun _ hx => hx.1)).measurable_piecewise continuousOn_const
      (isClosed_exterior Ω ρ ξ).measurableSet
  convert! hm using 1

end PlanarArxiv.Construction
