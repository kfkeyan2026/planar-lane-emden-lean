import PaperResidualActualLocalSource
import ResidualActualTail
import PaperResidualProjectionIdentity
import ResidualWeightFacts
import GeometricUniformRemainder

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

/-- The genuine residual on each core combines its own nonlinear increment
with every other actual source and the exact finite-sum Laplacian identity. -/
theorem uniform_actual_local_residual {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η ρ E Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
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
      (∀ j, Metric.ball (ξ j) (4*ρ) ⊆ Ω) →
      (∀ i j, i≠j → Disjoint (Metric.ball (ξ i) (4*ρ)) (Metric.ball (ξ j) (4*ρ))) →
      ∀ i : Fin n, ∀ x ∈ Ω, x ∈ Metric.ball (ξ i) (3*ρ) →
      let ε := Real.exp (-(p*concentrationRate κ))
      |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
        |actualErrorV hΩ hΩb hgraph p κ ξ z i x| ≤ Cg*‖x-ξ i‖ →
      |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x| ≤ Cr*ε^(m-2)/p →
      (|projectedResidualU hΩ hΩb hgraph p κ hp hq ξ z RU RV x|+
        |projectedResidualV hΩ hΩb hgraph p κ hp hq ξ z RU RV x|)/
        residualWeight σ (fun j => Real.exp (-(p*concentrationRate κ+(z j).1))) ξ x ≤ C*ε^η/p := by
  obtain ⟨P₁,A,hP₁,hA,hlocal⟩ := uniform_actual_local_source (n:=n) hΩ hΩb hgraph
    hJ hk₀ hk hm hσ hη hη1 hηm (show 0 ≤ 3*ρ by positivity) hE hCg hCr
  obtain ⟨P₂,B,_hP₂,hB,htail⟩ := uniform_actual_source_subset_tail (n:=n) hJ hk₀ hk hm hE hρ
  refine ⟨max P₁ P₂,A+B,hP₁.trans_le (le_max_left _ _),add_pos hA hB,?_⟩
  intro p κ hpP hκ
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hpP
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans hpP
  obtain ⟨hp2,hq2,hl⟩ := hlocal p κ hp₁ hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ z hz RU RV hspec hmatch hinside hsep i x hx hxR
  dsimp only
  intro he hr
  have hs := hl hp hq ξ z hz RU RV hspec hmatch i x hx hxR he hr
  have hd := (separated_local_ball hρ ξ hinside hsep i hxR).2
  have ht := htail p κ hp₂ hκ hp hq ξ z hz (Finset.univ.erase i) x hd
  let ε := Real.exp (-(p*concentrationRate κ))
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hlam : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow : ε^(m-2) ≤ ε^η := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have ht' := ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le) hp0.le)
  have hid := (projected_residual_source_identity hΩ hΩb hgraph p κ hp hq ξ z RU RV
    (fun j => ⟨(hspec j).1,(hspec j).2.1,(hspec j).2.2.1,(hspec j).2.2.2.1⟩) x hx).2.2 i
  have hw := residualWeight_bounds σ (fun j => Real.exp (-(p*concentrationRate κ+(z j).1)))
    ξ (fun _ => Real.exp_pos _) x
  have hwi := scaledBubbleWeight_pos σ (Real.exp_pos (-(p*concentrationRate κ+(z i).1))) (ξ i) x
  have hs' :
      (|(max (matchedCellV p κ hp hq ξ z i x) 0)^p-
          (∑ j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)^p|+
        |(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p)-
          (∑ j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)^(κ*p)|)/
          scaledBubbleWeight σ (Real.exp (-(p*concentrationRate κ+(z i).1))) (ξ i) x ≤ A*ε^η/p := by
    simpa only [scaledBubbleWeight,abs_sub_comm,div_eq_mul_inv,mul_comm,ε] using hs
  have hh := weighted_pair_split hid.1 hid.2 hw.1 hwi (hw.2 i) hs' ht'
  convert! hh using 1
  ring

end PlanarArxiv.Construction
