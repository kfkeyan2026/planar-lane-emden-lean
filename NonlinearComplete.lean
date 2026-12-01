import NonlinearActualRemainder
import LinearActualBranchGeometricSources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Metric
open scoped BigOperators
namespace RadialPower.Residual
open LinearInverse ProjectionCell MatchingGreen Geometric Matching ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The full manuscript nonlinear lemma on the actual constructed matching
branch. Its two weighted estimates hold on every radius up to C0/p with common
constants before all parameters. Geometric errors, projections and the global
second-derivative estimate are derived, rather than supplied as hypotheses.
The nonnegative base sums and physicalNonlinearRemainder_of_nonneg identify
the displayed positive-part remainders with the literal manuscript powers. -/
theorem actual_full_nonlinear_remainder {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ σ C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hσ:0 < σ) (hσ2:σ ≤ 2) (hσm:2+σ ≤ m)
    (hC₀:0 < C₀) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) (hρ:0 < ρ)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃(U:Set (Fin N→E)) (P C:ℝ),IsOpen U ∧ K⊆U ∧ 0 < P ∧ 0 < C ∧
      ∀p κ:ℝ,P ≤ p→κ∈Icc k₀ k₁→2 < p ∧ 2 < κ*p ∧
      ∀hp:1 < p,∀hq:1 < κ*p,
      ∃z:(Fin N→E)→Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ‖ < 1) ∧
        ∀ξ∈K,∃RU RV:Fin N→E→ℝ,
          ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
          (∀x∈closure Ω,0 ≤ ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x) ∧
          (∀x∈closure Ω,0 ≤ ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x) ∧
          NonlinearRemainderEstimates Ω
            (residualWeight σ (fun j=>Real.exp (-(p*concentrationRate κ+(z ξ j).1))) ξ)
            (fun x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x)
            (fun x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x)
            p (κ*p) C C₀ := by
  obtain ⟨U,P₀,_Cs,Cg,H,hU,hKU,hP₀,_hCs,hCg,hH,hmain⟩:=actual_branch_geometric_rescaled_sources
    (χ:=fun _=>0) (B:=0) hΩ hb hgraph hJ hk₀ hk hm hK hsub hρ
    (by linarith : 0 ≤ 2+σ) hσ2 hinside hsep (by intro t; simp)
  obtain ⟨P₁,C,_hP₁,hC,hbound⟩:=actual_nonlinear_remainder_bounds
    (H:=H) (Cg:=Cg) (Cr:=Cg) hΩ hb hgraph hJ hk₀ hk hm hσm hρ hH hCg.le hCg.le hC₀.le hK hinside
  refine ⟨U,max P₀ P₁,C,hU,hKU,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hdata⟩:=hmain p κ ((le_max_left _ _).trans hpP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hproj⟩:=hdata hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hzb,herr,hrem,_hRHS⟩:=hproj ξ hξ
  let d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K:={
    p:=p
    κ:=κ
    hκ:=hκ
    hp:=hp
    hq:=hq
    ξ:=ξ
    hξ:=hξ
    z:=z ξ
    RU:=RU
    RV:=RV
    hz:=hzb
    hspec:=hspec
    hmatch:=(hz ξ (hKU hξ)).1
    herr:=herr
    hrem:=hrem }
  have hd:P₁ ≤ d.p:=(le_max_right _ _).trans hpP
  exact ⟨RU,RV,hspec,hbound d hd⟩

end RadialPower.Residual
