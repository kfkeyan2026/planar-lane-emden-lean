import PaperResidualGlobalPotential
import LinearPhysicalScaleBounds
import PaperResidualExteriorUniformRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open scoped NNReal
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary
open Residual Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual projected potentials have uniformly bounded coefficients after
rescaling at every physical concentration center. Both the core estimate and
the exterior remainder bound are derived from the accepted nonlinear results. -/
theorem uniform_actual_rescaled_potential {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ E Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m)
    (hρ : 0 < ρ) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K, ∀ i, Metric.ball (ξ i) (4*ρ)⊆Ω) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ ξ∈K, ∀ z : Fin n → ℝ×ℝ,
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
      ∀ i : Fin n, ∀ x ∈ Ω,
        (Real.exp (-(p*concentrationRate κ+(z i).1)))^2 *
          (projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
            projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x) ≤ C := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hmain⟩ := uniform_actual_global_potential (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm hρ hE hCg hCr
  obtain ⟨P₁,hP₁,htail⟩ := uniform_actual_exterior_remainder (n:=n)
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE (M:=0) (by norm_num) hK hinside
  let C := C₀*(n*Real.exp (4*E))+Real.exp (2*E)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  obtain ⟨_,_,hb⟩ := hmain p κ ((le_max_left _ _).trans hpP) hκ
  obtain ⟨hp2,hq2,hr⟩ := htail p κ ((le_max_right _ _).trans hpP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ hξ z hz RU RV hspec hmatch
  dsimp only
  intro herr hrem i x hx
  have hpot := hb hp hq ξ z hz RU RV hspec hmatch herr hrem x hx
  have hrp := (hr hp hq ξ hξ z RU RV hz hspec).2.2.2 x
  have hκ0 : 0<κ := hk₀.trans_le hκ.1
  have hp0 : 0≤p := by linarith
  let δ := fun j : Fin n => Real.exp (-(p*concentrationRate κ+(z j).1))
  have hscale : (δ i)^2 ≤ Real.exp (2*E) := physical_scale_sq_bound hp0 hκ0 (hz i).1
  have hsum : (δ i)^2*(∑j,potentialBubbleTail m (δ j) (ξ j) x) ≤ n*Real.exp (4*E) :=
    actual_rescaled_bubble_sum_bound (by linarith) (fun j => (z j).1) (fun j => (hz j).1) ξ i x
  have hr1 : projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV x ≤ 1 := by
    have hh := hrp.2.1
    simp only [Real.rpow_zero,one_mul] at hh
    exact hh.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp0))
  have hscaled := mul_le_mul_of_nonneg_left hpot (sq_nonneg (δ i))
  have htailbound : (δ i)^2*projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV x ≤ Real.exp (2*E) :=
    (mul_le_mul_of_nonneg_left hr1 (sq_nonneg (δ i))).trans (by simpa using hscale)
  change (δ i)^2*(_+_) ≤ C
  calc
    _ ≤ (δ i)^2*(C₀*(∑j,potentialBubbleTail m (δ j) (ξ j) x)+
      projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV x) := hscaled
    _ = C₀*((δ i)^2*(∑j,potentialBubbleTail m (δ j) (ξ j) x))+
      (δ i)^2*projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV x := by ring
    _ ≤ C₀*(n*Real.exp (4*E))+Real.exp (2*E) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum hC₀.le) htailbound

end PlanarArxiv.Construction
