import LinearCutoffDiscrepancy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting MeasureTheory
open scoped BigOperators
namespace RadialPower.Residual
open Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
/-- Actual matched potentials, with a bounded cutoff supported in the fixed
core. The true L1 estimate is derived from the accepted actual source result. -/
theorem uniform_actual_cutoff_potential_integral {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u R E Cg Cr η B : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hB0 : 0 ≤ B) :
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
      ∀ χ : Plane→ℝ, Continuous χ → (∀x,|χ x|≤B) →
      (∀x,x∉Metric.ball (ξ i) R→χ x=0) →
      IntegrableOn (fun x=>|χ x| *localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ z RU RV i x) Ω ∧
      (∫x in Ω,|χ x| *localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ z RU RV i x) ≤ C*ε^η := by
  obtain ⟨P,C,hP,hC,hint⟩ := uniform_actual_potential_integral (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm hη hη1 hηm hR hE hCg hCr
  refine ⟨P,B*C+1,hP,by positivity,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hint⟩ := hint p κ hpP hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ z hz RU RV hspec hmatch i hball
  dsimp only
  intro hErr hRem χ hχ hB hzero
  obtain ⟨hi,hbound⟩ := hint hp hq ξ z hz RU RV hspec hmatch i hball hErr hRem
  have hnon (x : Plane) (_hx : x∈Metric.ball (ξ i) R) :
      0≤localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ z RU RV i x :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨hiχ,hχbound⟩ := ProjectedLinear.cutoff_core_integral_bound
    (Ω:=Ω) measurableSet_ball hi hnon hχ hB hzero
  refine ⟨hiχ,?_⟩
  have hm := mul_le_mul_of_nonneg_left hbound hB0
  have heps : 0≤(Real.exp (-(p*concentrationRate κ)))^η :=
    Real.rpow_nonneg (Real.exp_pos _).le _
  nlinarith

end RadialPower.Residual
#print axioms RadialPower.Residual.uniform_actual_cutoff_potential_integral
