import PaperCoreLogEstimates
import PaperActualLinearBackground

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual geometric construction supplies a background at every parameter
in the whole compact parameter set. All uniform constants precede p, kappa
and the configuration. No background or matching root is supplied as input. -/
theorem actual_matching_background_family {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) (hρ:0 < ρ)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃H Cg P:ℝ,0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ ∀p:ℝ,P ≤ p →
      ∃d:(Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
        (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
        (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) := by
  classical
  obtain ⟨U,P,_Cs,H,Cg,_hU,hKU,hP,_hCs,hH,hCg,hGeo⟩:=
    core_logarithmic_integrability (σ:=1) (B:=0) (χ:=fun _=>0)
      hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hK hsub hρ (by norm_num)
      hinside hsep continuous_const (by simp)
  refine ⟨H,Cg,P,hH,hCg,hP,?_⟩
  intro p hpP
  have hex (t:Icc k₀ k₁ × K):
      ∃d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
        d.p=p ∧ d.κ=t.1 ∧ d.ξ=t.2 ∧
        ‖d.z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1 := by
    obtain ⟨hp2,hq2,hmain⟩:=hGeo p t.1 hpP t.1.property
    have hp:1 < p:=by linarith
    have hq:1 < (t.1:ℝ)*p:=by linarith
    obtain ⟨z,_hzC,hz,hproj⟩:=hmain hp hq
    obtain ⟨RU,RV,hspec,hzb,herr,hrem,_hrhs⟩:=hproj t.2 t.2.property
    let d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K:={
      p:=p
      κ:=t.1
      hκ:=t.1.property
      hp:=hp
      hq:=hq
      ξ:=t.2
      hξ:=t.2.property
      z:=z t.2
      RU:=RU
      RV:=RV
      hz:=hzb
      hspec:=hspec
      hmatch:=(hz t.2 (hKU t.2.property)).1
      herr:=herr
      hrem:=hrem}
    exact ⟨d,rfl,rfl,rfl,(hz t.2 (hKU t.2.property)).2⟩
  choose d hdp hdk hdx htube using hex
  exact ⟨d,hdp,hdk,hdx,htube⟩

end PlanarArxiv.Construction
