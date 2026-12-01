import PaperActualBackgroundFamily
import PaperNonlinearSameBranchMultiplierFixedPoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ProjectedLinear RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual geometry and the actual nonlinear fixed-point construction are
assembled over the whole parameter set. Backgrounds, the inverse, corrections
and common multipliers are all constructed, with genuine parameter
continuity in the spatial C1 norm and both smallness bounds. No family is assumed as input. -/
theorem actual_matching_nonlinear_family {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃H Cg P M C:ℝ,0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < C ∧ ∀p:ℝ,P ≤ p →
      ∃d:(Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
      (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
      (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
      ∃S:(Icc k₀ k₁ × K) → ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∃z:(Icc k₀ k₁ × K) → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∃c:(Icc k₀ k₁ × K) → (Fin N×Fin 2→ℝ),
      Continuous S ∧ Continuous z ∧ Continuous c ∧ (∀t,
        let a:=(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η
        let F:=-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
          (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
        ‖z t‖ ≤ M*a ∧ ‖(z t).1‖+‖(z t).2‖ ≤ 2*M*a ∧ 2*M*a ≤ 1/(d t).p ∧
        (S t F).1=z t ∧ (S t F).2=c t ∧
        (d t).Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
          (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t) ∧
        (∑j,|c t j|) ≤ C*a/(d t).p ∧
        ∀z',‖z'‖ ≤ M*a →
          (S t (-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
            (d t).hp (d t).hq (d t).closedV (d t).closedU z')).1=z' → z'=z t) ∧ ∀t₀:Icc k₀ k₁ × K,
      (∀t,ContDiffOn ℝ 1 (closedDatumExtension (z t).1) (closure Ω) ∧
        ContDiffOn ℝ 1 (closedDatumExtension (z t).2) (closure Ω)) ∧
      ∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
        |closedDatumExtension (z t).1 x-closedDatumExtension (z t₀).1 x|+
        ‖fderivWithin ℝ (closedDatumExtension (z t).1) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (z t₀).1) (closure Ω) x‖+
        (|closedDatumExtension (z t).2 x-closedDatumExtension (z t₀).2 x|+
        ‖fderivWithin ℝ (closedDatumExtension (z t).2) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (z t₀).2) (closure Ω) x‖)<ε := by
  obtain ⟨H,Cg,PG,hH,hCg,hPG,hGeo⟩:=actual_matching_background_family
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith : 2 < m) hK hsub hρ hinside hsep
  obtain ⟨PF,M,C,hPF,hM,hC,hFix⟩:=actual_same_branch_nonlinear_fixed_points_with_multipliers
    (H:=H) (Cg:=Cg) (Cr:=Cg) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le
    hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨H,Cg,PG+PF,M,C,hH,hCg,by positivity,hM,hC,?_⟩
  intro p hp
  obtain ⟨d,hdp,hdk,hdx,htube⟩:=hGeo p (by linarith)
  exact ⟨d,hdp,hdk,hdx,htube,hFix p (by linarith) d hdp hdk hdx (fun t=>(htube t).le)⟩

end PlanarArxiv.Construction
