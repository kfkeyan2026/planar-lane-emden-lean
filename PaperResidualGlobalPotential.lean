import PaperConstructionPotentials
import PaperResidualExteriorRemainder
import PaperResidualActualNormalization
import PaperResidualActualLocalPotential
import PaperActualProjectedPotentialC1
import ProjectionParameterShift

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def potentialBubbleTail (m δ : ℝ) (ξ x : Plane) : ℝ :=
  (1/δ^2)*(1+‖x-ξ‖/δ)^(-m)

/-- The original global potential majorant with the actual exterior
remainder. Core bounds are derived from the genuine nonlinear estimates;
the exterior case uses the exact definition of the remainder. -/
theorem uniform_actual_global_potential {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ E Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m)
    (hρ : 0 < ρ) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → 2 ≤ p ∧ 2 ≤ κ*p ∧
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ ξ : Fin n → Plane, ∀ z : Fin n → ℝ×ℝ,
      (∀ j, |(z j).1| ≤ E ∧ |(z j).2| ≤ E) → ∀ RU RV : Fin n → Plane → ℝ,
      (∀ j,
        IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z j x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) ∧
        IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (fun _ => 0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (fun _ => 0) (frontier Ω)) →
      matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y => canonicalGreen hΩ hΩb hgraph (x,y)) ξ z = 0 →
      let ε := Real.exp (-(p*concentrationRate κ))
      (∀ i x, x ∈ Metric.ball (ξ i) (3*ρ) →
        |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
          |actualErrorV hΩ hΩb hgraph p κ ξ z i x| ≤ Cg*‖x-ξ i‖) →
      (∀ i x, x ∈ Metric.ball (ξ i) (3*ρ) →
        |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
          |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x| ≤ Cr*ε^(m-2)/p) →
      ∀ x ∈ Ω,
        projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
          projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x ≤
        C*(∑ i, potentialBubbleTail m (Real.exp (-(p*concentrationRate κ+(z i).1))) (ξ i) x)+
          projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV x := by
  classical
  obtain ⟨P,C,hP,hC,hPot⟩ := uniform_actual_local_potential (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm (show 0 ≤ 3*ρ by positivity) hE hCg hCr
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hPot⟩ := hPot p κ hpP hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ z hz RU RV hspec hmatch
  dsimp only
  intro hErr hRem x hx
  have hT (j : Fin n) : 0 ≤ potentialBubbleTail m (Real.exp (-(p*concentrationRate κ+(z j).1))) (ξ j) x := by
    dsimp [potentialBubbleTail]
    positivity
  have hS : 0 ≤ C*(∑ j, potentialBubbleTail m (Real.exp (-(p*concentrationRate κ+(z j).1))) (ξ j) x) :=
    mul_nonneg hC.le (Finset.sum_nonneg (fun j _ => hT j))
  rw [projectedExteriorRemainder_eq_on_closure hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV (subset_closure hx)]
  by_cases hAway : ∀ i, ρ ≤ ‖x-ξ i‖
  · rw [if_pos hAway]
    linarith
  · rw [if_neg hAway,add_zero]
    push Not at hAway
    obtain ⟨i,hi⟩ := hAway
    have hxCore : x ∈ Metric.ball (ξ i) (3*ρ) := by
      rw [Metric.mem_ball,dist_eq_norm]
      linarith
    have hb := (hPot hp hq ξ z hz RU RV hspec hmatch i x hx hxCore
      (hErr i x hxCore) (hRem i x hxCore)).2
    let δ := Real.exp (-(p*concentrationRate κ+(z i).1))
    have hδ : 0 < δ := Real.exp_pos _
    have hSingle : projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
        projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x ≤
        C*potentialBubbleTail m δ (ξ i) x := by
      calc
        _ ≤ (C*(1+δ⁻¹*‖x-ξ i‖)^(-m))/δ^2 :=
          (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by
            simpa only [projectedPotentialU,projectedPotentialV,δ,mul_comm] using hb)
        _ = _ := by
          dsimp [potentialBubbleTail]
          simp only [div_eq_mul_inv,mul_comm (‖x-ξ i‖) δ⁻¹]
          ring
    exact hSingle.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)) hC.le)

end PlanarArxiv.Construction
