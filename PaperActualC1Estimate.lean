import PaperActualC1LinearData
import PaperActualNormalization
import LinearPairSupremum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Common P,C give the genuine Cp times source-star estimate, including
the original sum of the two separate component suprema. -/
theorem actual_C1_projected_uniform_estimate {N:ℕ} {Ω:Set E}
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
      ∀d:ActualC1LinearData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K,
      P≤d.p →
      (∀x∈Ω,|d.u x|+|d.v x|≤C*d.p*d.sourceSize σ) ∧
      starGauge Ω (fun _=>1) d.u+starGauge Ω (fun _=>1) d.v≤C*d.p*d.sourceSize σ := by
  obtain ⟨P,C,hP,hC,hMain⟩:=normalized_projected_uniform_bound hΩ hb hgraph hholder hα hα1 hJ hk₀ hk
    hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨P,2*C,hP,by positivity,?_⟩
  intro d hdp
  let M:=pairSupremum Ω d.u d.v
  have hs:=continuous_pair_supremum hb d.hu d.hv
  have hS:=d.sourceSize_nonneg σ
  have hp0:0<d.p := zero_lt_one.trans d.hp
  have hM:M≤C*d.p*d.sourceSize σ := by
    by_cases hMz:M=0
    · rw [hMz]
      exact mul_nonneg (mul_nonneg hC.le hp0.le) hS
    · have hMpos:0<M := lt_of_le_of_ne hs.2.1 (Ne.symm hMz)
      obtain ⟨e,hep,hes,_⟩:=normalized_projected_data_of_bound hΩ hb hgraph
        d.p d.κ d.hκ d.hp d.hq d.ξ d.hξ d.z d.RU d.RV d.hz d.hspec d.hmatch d.herr d.hrem
        d.u d.v d.f d.g d.c d.hf d.hg d.hu d.hv d.hf1 d.hg1 d.hPu d.hPv d.horth
        hMpos hs.2.2.1 (hs.2.2.2 hMpos) σ
      have he:=hMain e (by simpa only [hep] using hdp)
      rw [hep,hes] at he
      have he':1≤(C*d.p*d.sourceSize σ)/M := by
        simpa only [mul_div_assoc,ActualC1LinearData.sourceSize] using he
      simpa only [one_mul] using (le_div_iff₀ hMpos).mp he'
  constructor
  · intro x hx
    have hsmall:=hs.2.2.1 x hx
    have hnn:0≤C*d.p*d.sourceSize σ := mul_nonneg (mul_nonneg hC.le hp0.le) hS
    dsimp [M] at hM
    nlinarith only [hsmall,hM,hnn]
  · have hsum:=component_suprema_le_pair hb d.hu d.hv
    dsimp [M] at hM
    nlinarith only [hsum,hM]

end PlanarArxiv.Construction
