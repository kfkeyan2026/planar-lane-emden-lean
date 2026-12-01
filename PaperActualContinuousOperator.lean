import PaperActualHomogeneousKernel
import PaperContinuousCoupledFredholm
import PaperActualC1LinearData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/- A common threshold gives a genuine bounded linear inverse for every continuous forcing. -/
theorem actual_continuous_projected_solution_operator {N:ℕ} {Ω:Set E}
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
    ∃P:ℝ,0<P ∧ ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P≤d.p → ∃S:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∀(f g:E→ℝ) (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω)),
        let z:=S (closedContinuousDatum hb f hf,closedContinuousDatum hb g hg)
        d.Solution χ f g (closedDatumExtension z.1.1) (closedDatumExtension z.1.2) z.2 ∧
        ContDiffOn ℝ 1 (closedDatumExtension z.1.1) (closure Ω) ∧
        ContDiffOn ℝ 1 (closedDatumExtension z.1.2) (closure Ω) ∧
        EqOn (closedDatumExtension z.1.1) (fun _=>0) (frontier Ω) ∧
        EqOn (closedDatumExtension z.1.2) (fun _=>0) (frontier Ω) ∧
        ∀u v c,d.Solution χ f g u v c →
          EqOn u (closedDatumExtension z.1.1) (closure Ω) ∧
          EqOn v (closedDatumExtension z.1.2) (closure Ω) ∧ c=z.2 := by
  obtain ⟨P₀,hP₀,hzero⟩:=actual_homogeneous_projected_kernel_zero hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨max P₀ (max 3 (3/k₀)),hP₀.trans_le (le_max_left _ _),?_⟩
  intro d hdp
  have hp3 : 3≤d.p := (le_max_left _ _).trans ((le_max_right _ _).trans hdp)
  have hpdiv : 3/k₀≤d.p := (le_max_right _ _).trans ((le_max_right _ _).trans hdp)
  have hp0 : 0≤d.p := le_of_lt (zero_lt_one.trans d.hp)
  have hq3 : 3≤d.κ*d.p := by
    have hd : 3≤d.p*k₀ := (div_le_iff₀ hk₀).mp hpdiv
    nlinarith [mul_le_mul_of_nonneg_right d.hκ.1 hp0]
  obtain ⟨ha,hb'⟩:=actual_projected_potentials_contDiff_one hΩ hb hgraph
    d.p d.κ d.hp d.hq (by linarith) (by linarith) d.ξ d.z d.RU d.RV d.hspec
  have hq : ∀i,ContinuousOn (d.testingWeight χ i) (closure Ω) := by
    intro i
    exact (translationTestingWeight_contDiff (show ContDiff ℝ 1 χ from hχ.of_le (by norm_num)) hnear _ _ _).continuous.continuousOn
  have hker : ∀u v c,d.Solution χ (fun _=>0) (fun _=>0) u v c →
      EqOn u (fun _=>0) (closure Ω) ∧ EqOn v (fun _=>0) (closure Ω) ∧ c=0 := by
    intro u v c hs
    exact hzero (d.toC1Data χ (fun _=>0) (fun _=>0) u v c
      continuousOn_const continuousOn_const contDiffOn_const contDiffOn_const hs)
      ((le_max_left _ _).trans hdp) rfl rfl
  obtain ⟨S,hS⟩:=continuous_coupled_solution_operator hΩ hb hgraph
    d.potentialU d.potentialV (d.testingWeight χ) ha.continuousOn hb'.continuousOn hq hker
  refine ⟨S,?_⟩
  intro f g hf hg
  obtain ⟨hs,hunique⟩:=hS f g hf hg
  have hQ:=matchedMultiplierSource_contDiff (show ContDiff ℝ 1 χ from hχ.of_le (by norm_num)) hnear d.p d.κ d.ξ d.z
    (S (closedContinuousDatum hb f hf,closedContinuousDatum hb g hg)).2
  obtain ⟨hu1,huz⟩:=continuous_forcing_weak_solution_C1 hΩ hb hgraph
    ((ha.continuousOn.mul hs.hv).add (hf.add hQ.continuous.continuousOn)) hs.hPu hs.hu
  obtain ⟨hv1,hvz⟩:=continuous_forcing_weak_solution_C1 hΩ hb hgraph
    ((hb'.continuousOn.mul hs.hu).add (hg.add hQ.continuous.continuousOn)) hs.hPv hs.hv
  exact ⟨hs,hu1,hv1,huz,hvz,hunique⟩

end PlanarArxiv.Construction

