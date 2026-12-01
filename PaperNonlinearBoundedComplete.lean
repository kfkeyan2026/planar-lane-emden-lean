import PaperNonlinearBoundedActual
import PaperGeometricComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Metric
open scoped BigOperators
namespace PlanarArxiv.Construction
open LinearInverse ProjectionCell MatchingGreen Geometric Matching ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The full manuscript nonlinear lemma on the actual constructed matching
branch. Its two weighted estimates hold on every radius up to C0/p with common
constants before all parameters. Geometric errors, projections and the global
second-derivative estimate are derived, rather than supplied as hypotheses.
The nonnegative base sums and physicalNonlinearRemainder_of_nonneg identify
the displayed positive-part remainders with the literal manuscript powers. -/
theorem actual_full_bounded_nonlinear_remainder {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u ρ σ C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hσm:2+σ ≤ m)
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
          BoundedNonlinearRemainderEstimates Ω
            (residualWeight σ (fun j=>Real.exp (-(p*concentrationRate κ+(z ξ j).1))) ξ)
            (fun x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x)
            (fun x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x)
            p (κ*p) C C₀ := by
  obtain ⟨U,P₀,Cg,hU,hKU,hP₀,hCg,hmain⟩ := actual_full_local_geometric_errors
    hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hK hsub hρ hinside hsep
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁)
    hΩ hb hgraph hk₀ hK hsub
  let H := L+1
  have hH : 0 ≤ H := by dsimp [H]; linarith
  obtain ⟨P₁,C,_hP₁,hC,hbound⟩:=actual_bounded_nonlinear_remainder_bounds
    (H:=H) (Cg:=Cg) (Cr:=Cg) hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hσm hρ hH hCg.le hCg.le hC₀.le hK hinside
  refine ⟨U,max P₀ P₁,C,hU,hKU,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hdata⟩:=hmain p κ ((le_max_left _ _).trans hpP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hproj⟩:=hdata hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hgeometry⟩ := hproj ξ hξ
  have hzbound : ‖z ξ‖ ≤ H :=
    (norm_le_norm_sub_add (z ξ) (leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ)).trans
      (by dsimp [H]; linarith [(hz ξ (hKU hξ)).2,hlead κ hκ ξ hξ])
  have hzb (i : Fin N) : |(z ξ i).1| ≤ H ∧ |(z ξ i).2| ≤ H := by
    have hn := (norm_le_pi_norm (z ξ) i).trans hzbound
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ i)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (z ξ i)).trans hn⟩
  have herr : ∀i x,x∈ball (ξ i) (3*ρ) →
      |actualErrorU hΩ hb hgraph p κ ξ (z ξ) i x|+
        |actualErrorV hΩ hb hgraph p κ ξ (z ξ) i x| ≤ Cg*‖x-ξ i‖ :=
    fun i x hx => ((hgeometry i).2.2 x hx).2.2.1
  have hrem : ∀i x,x∈ball (ξ i) (3*ρ) →
      |localRemainderU hΩ hb hgraph p κ hp hq ξ (z ξ) RU i x|+
        |localRemainderV hΩ hb hgraph p κ hp hq ξ (z ξ) RV i x| ≤
          Cg*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p :=
    fun i x hx => ((hgeometry i).2.2 x hx).2.2.2.2.2.2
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

end PlanarArxiv.Construction
