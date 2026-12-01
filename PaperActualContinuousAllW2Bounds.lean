import PaperActualContinuousBounds
import PaperFiniteC2AllExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction ENNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same uniform continuous-data inverse and identical u/v/c also satisfy
true W2,r on the original domain for every finite r>1. All higher weak
derivatives come from the actual PDE; the inverse and estimates remain the same. -/
theorem actual_continuous_solution_with_W2_all_bounds {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P≤d.p → ∃S:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∀(f g:E→ℝ) (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω)),
        let z:=S (closedContinuousDatum hb f hf,closedContinuousDatum hb g hg)
        let u:=closedDatumExtension z.1.1
        let v:=closedDatumExtension z.1.2
        d.Solution χ f g u v z.2 ∧
        ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
        EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
        starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ C*d.p*d.forcingSize σ f g ∧
        (∑j,|z.2 j|)≤C*(d.forcingSize σ f g+
          (Real.exp (-(d.p*concentrationRate d.κ)))^η*
            (starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)) ∧
        (∀ r : ℝ, 1 < r →
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal r) u Ω ∧
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal r) v Ω) ∧
        ∀u' v' c',d.Solution χ f g u' v' c' →
          EqOn u' u (closure Ω) ∧ EqOn v' v (closure Ω) ∧ c'=z.2 := by
  obtain ⟨P,C,hP,hC,hall⟩ := actual_continuous_solution_with_uniform_bounds hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨P,C,hP,hC,?_⟩
  intro d hdp
  obtain ⟨S,hS⟩ := hall d hdp
  refine ⟨S,?_⟩
  intro f g hf hg
  obtain ⟨hs,hu1,hv1,huz,hvz,hn,hcoef,hunique⟩ := hS f g hf hg
  refine ⟨hs,hu1,hv1,huz,hvz,hn,hcoef,?_,hunique⟩
  intro r hr
  exact d.solution_memWkp_all_exponents (hχ.of_le (by norm_num)) hnear hf hg hs hr

end PlanarArxiv.Construction
