import PaperResidualActualLocalPotential
import PaperConstructionPotentials
import ResidualPotentialIntegral
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set RadialShooting MeasureTheory
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original local discrepancy has a genuine Lebesgue integral and a
common C*epsilon^eta bound. All classical, geometric and matching inputs are
the already established actual objects; no potential-integral hypothesis is used. -/
theorem uniform_actual_potential_integral {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u R E Cg Cr η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) :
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
      ∀ i : Fin n, Metric.ball (ξ i) R ⊆ Ω →
      let ε := Real.exp (-(p*concentrationRate κ))
      (∀ x ∈ Metric.ball (ξ i) R,
        |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
          |actualErrorV hΩ hΩb hgraph p κ ξ z i x| ≤ Cg*‖x-ξ i‖) →
      (∀ x ∈ Metric.ball (ξ i) R,
        |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
          |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x| ≤ Cr*ε^(m-2)/p) →
      IntegrableOn (localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ z RU RV i) (Metric.ball (ξ i) R) ∧
      (∫ x in Metric.ball (ξ i) R, localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ z RU RV i x) ≤ C*ε^η := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hPot⟩ := uniform_actual_local_potential (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm hR hE hCg hCr
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hlow : 0 < k₀/(2*(1+k₁)) := by positivity
  obtain ⟨P₁,_hP₁,hSmall⟩ := uniform_physical_scale_small (E:=E) hlow (show (0:ℝ) < 1 by norm_num)
  let Q : ℝ := (R+1)*(Real.exp E)^η+1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hMass := decayMass_nonneg (m-η)
  refine ⟨max P₀ P₁,C₀*Q*decayMass (m-η)+1,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hpP
  have hp₁ : P₁ ≤ p := (le_max_right _ _).trans hpP
  obtain ⟨hp2,hq2,hPot⟩ := hPot p κ hp₀ hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ z hz RU RV hspec hmatch i hBall
  dsimp only
  intro hErr hRem
  let L := p*concentrationRate κ+(z i).1
  let δ := Real.exp (-L)
  let ε := Real.exp (-(p*concentrationRate κ))
  let F := localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ z RU RV i
  obtain ⟨_,hlam,_⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hlam0 : 0 < concentrationRate κ := hlow.trans_le hlam
  obtain ⟨hδ,hδ1⟩ := hSmall p (concentrationRate κ) (z i).1 hp₁ hlam (hz i).1
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by linarith : 0 ≤ p) hlam0.le))
  have hδε : δ ≤ Real.exp E*ε := (physical_scale_ratio (hz i).1).2
  have hc : ContinuousOn F (Metric.ball (ξ i) R) :=
    (localPotentialDiscrepancy_continuousOn hΩ hΩb hgraph p κ hp hq ξ z RU RV
      (fun j => (hspec j).2.2.1) (fun j => (hspec j).2.2.2.1) i).mono
      (fun _ hx => subset_closure (hBall hx))
  have hF0 : ∀ x ∈ Metric.ball (ξ i) R, 0 ≤ F x := by
    intro x _
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hF : ∀ x ∈ Metric.ball (ξ i) R,
      δ^2*F x ≤ C₀*(δ*(‖x-ξ i‖/δ)+ε^(m-2))*(1+‖x-ξ i‖/δ)^(-m) := by
    intro x hx
    have hb := (hPot hp hq ξ z hz RU RV hspec hmatch i x (hBall hx) hx (hErr x hx) (hRem x hx)).1
    simpa only [F,localPotentialDiscrepancy,projectedPotentialU,projectedPotentialV,
      δ,L,ε,div_eq_mul_inv,mul_comm] using hb
  obtain ⟨hInt,hBound⟩ := core_potential_integral_bound (ξ i) F hδ hδ1 hR hη hη1 hηm
    (show 0 ≤ Real.exp E by positivity) hε hε1 hδε hC₀.le hc hF0 hF
  refine ⟨hInt,?_⟩
  have hGain : 0 ≤ ε^η := Real.rpow_nonneg hε.le _
  change _ ≤ (C₀*Q*decayMass (m-η)+1)*ε^η
  change _ ≤ (C₀*Q*decayMass (m-η))*ε^η at hBound
  linarith

end PlanarArxiv.Construction
