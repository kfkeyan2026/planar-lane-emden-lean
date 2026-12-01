import NonlinearActualCorrection
import LinearActualBranchGeometricSources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual matching construction supplies every geometric input of the
nonlinear correction. Constants precede all p, kappa and configurations;
the resulting background retains precisely that one matching branch. -/
theorem actual_matching_branch_nonlinear_correction {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) (hρ:0 < ρ)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃(U:Set (Fin N→E)) (P C H Cg:ℝ),
      IsOpen U ∧ K⊆U ∧ 0 < P ∧ 0 < C ∧ 0 ≤ H ∧ 0 < Cg ∧
      ∀p κ:ℝ,P ≤ p → κ∈Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
      ∀_hp:1 < p,∀_hq:1 < κ*p,
      ∃z:(Fin N→E)→Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ‖ < 1) ∧
        ∀ξ∈K,∃d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
          d.p=p ∧ d.κ=κ ∧ d.ξ=ξ ∧ d.z=z ξ ∧ Nonempty (ActualNonlinearCorrection d χ η C) := by
  obtain ⟨U,PG,_Cs,Cg,H,hU,hKU,hPG,_hCs,hCg,hH,hGeo⟩:=actual_branch_geometric_rescaled_sources
    hΩ hb hgraph hJ hk₀ hk (by linarith : 2 < m) hK hsub hρ
    (by linarith : 0 ≤ 2+σ) hσ2 hinside hsep hχb
  obtain ⟨PC,C,_hPC,hC,hFix⟩:=actual_background_nonlinear_correction (H:=H) (Cg:=Cg) (Cr:=Cg)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨U,max PG PC,C,H,Cg,hU,hKU,hPG.trans_le (le_max_left _ _),hC,hH,hCg,?_⟩
  intro p κ hP hκ
  obtain ⟨hp2,hq2,hmain⟩:=hGeo p κ ((le_max_left _ _).trans hP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hproj⟩:=hmain hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hzb,herr,hrem,_hrhs⟩:=hproj ξ hξ
  let d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K:={
    p:=p,κ:=κ,hκ:=hκ,hp:=hp,hq:=hq,ξ:=ξ,hξ:=hξ,z:=z ξ,RU:=RU,RV:=RV,
    hz:=hzb,hspec:=hspec,hmatch:=(hz ξ (hKU hξ)).1,herr:=herr,hrem:=hrem}
  exact ⟨d,rfl,rfl,rfl,rfl,hFix d ((le_max_right _ _).trans hP)⟩

end RadialPower.NonlinearFixedPoint
