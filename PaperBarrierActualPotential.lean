import PaperBarrierAbsorption
import PaperResidualGlobalPotential
import PaperResidualExteriorUniformRemainder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
open scoped NNReal
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearBarrier RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open Residual Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uniform_actual_projected_barrier {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ E Cg Cr σ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hσ : 0<σ) (hm : 2 + σ < m)
    (hρ : 0<ρ) (hE : 0≤E) (hCg : 0≤Cg) (hCr : 0≤Cr)
    {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃ (w : Plane→ℝ) (R U c P : ℝ),1≤R ∧ 0<U ∧ 0<c ∧ 0<P ∧
      ContDiffOn ℝ 2 w (closure Ω) ∧ IsH01Poisson Ω (fun _=>1) w ∧
      EqOn w (fun _=>0) (frontier Ω) ∧
      ∀p κ : ℝ,P≤p→κ∈Icc k₀ k₁→2≤p ∧ 2≤κ*p ∧
      ∀hp : 1<p,∀hq : 1<κ*p,∀ξ∈K,∀z : Fin n→ℝ×ℝ,
      (∀j,|(z j).1|≤E ∧ |(z j).2|≤E)→∀RU RV : Fin n→Plane→ℝ,
      (∀j,
        IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ z j x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) ∧
        IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (fun _=>0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (fun _=>0) (frontier Ω))→
      matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ z=0→
      let ε := Real.exp (-(p*concentrationRate κ))
      (∀i x,x∈ball (ξ i) (3*ρ)→
        |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
          |actualErrorV hΩ hΩb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖)→
      (∀i x,x∈ball (ξ i) (3*ρ)→
        |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
          |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x|≤Cr*ε^(m-2)/p)→
      let δ := fun i=>Real.exp (-(p*concentrationRate κ+(z i).1))
      ∀x∈exteriorDomain Ω R δ ξ,
        ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
        1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U ∧
        c*residualWeight σ δ ξ x≤ -Laplacian.laplacian (barrier w σ R δ ξ) x-
          (projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
            projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x)*barrier w σ R δ ξ x := by
  have hm2 : 2 < m := by linarith
  obtain ⟨P₁,A,hP₁,hA,hPot⟩ := uniform_actual_global_potential (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm2 hρ hE hCg hCr
  obtain ⟨P₂,_hP₂,hExt⟩ := uniform_actual_exterior_remainder
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm2 hρ hE (M:=0) (by norm_num) hK hinside
  obtain ⟨w,R,U,c,P₃,hR,hU,hc,_hP₃,hw,hPw,hz,hBar⟩ :=
    uniform_barrier_from_power_majorant hΩ hΩb hgraph hholder hα hα1 n hσ hm hA.le
  refine ⟨w,R,U,c,max P₁ (max P₂ P₃),hR,hU,hc,
    hP₁.trans_le (le_max_left _ _),hw,hPw,hz,?_⟩
  intro p κ hpP hκ
  have hp₁ : P₁≤p := (le_max_left _ _).trans hpP
  have hp₂ : P₂≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₃ : P₃≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨hp2,hq2,hPot⟩ := hPot p κ hp₁ hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ hξ z hz RU RV hspec hmatch
  dsimp only
  intro hErr hRem
  let δ (i : Fin n) := Real.exp (-(p*concentrationRate κ+(z i).1))
  let Q := fun x=>projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x+
    projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x
  let q := projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV
  have hnon (x : Plane) (hx : x∈Ω) : 0≤Q x := by
    have hh := actual_projected_sums_nonnegative hΩ hΩb hgraph p κ hp hq ξ z RU RV hspec
      x (subset_closure hx)
    exact add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hh.2.1 _))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hh.1 _))
  have hmajor (x : Plane) (hx : x∈Ω) :
      Q x≤A*(∑i,potentialBubbleTail m (δ i) (ξ i) x)+q x :=
    hPot hp hq ξ z hz RU RV hspec hmatch hErr hRem x hx
  have hext := (hExt p κ hp₂ hκ).2.2 hp hq ξ hξ z RU RV hz hspec
  have hsmall (x : Plane) (_hx : x∈Ω) : q x≤1/p := by
    have hh := (hext.2.2.2 x).2.2
    simpa only [Real.rpow_zero] using hh
  exact hBar p hp₃ δ ξ (fun i=>Real.exp_pos _) Q q hnon hmajor hsmall

end PlanarArxiv.Construction
