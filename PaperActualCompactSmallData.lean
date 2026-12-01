import PaperActualSmallDataSubsequence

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

/-- Compact positive exponent ratios suffice: their converging subsequence
and the subsequent common global zero subsequence are both constructed.
The original unknown pair, all matching data and multipliers stay synchronized. -/
theorem actual_projected_compact_small_data_subsequence {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ2:σ≤2) {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1)
    (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (p κ:ℕ→ℝ) (hpl:Tendsto p atTop atTop) (hκI:∀n,κ n∈Icc k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<κ n*p n) (ξ:ℕ→Fin N→E) (hξ:∀n,ξ n∈K)
    (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ)
    (hz:∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H)
    (hspec:∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp n) (hq n)
      (ξ n) (z n) (RU n) (RV n))
    (hmatch:∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0)
    (herr:∀n i x,x∈ball (ξ n i) (3*ρ) →
      |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
      |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖)
    (hrem:∀n i x,x∈ball (ξ n i) (3*ρ) →
      |localRemainderU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) i x|+
      |localRemainderV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) i x|≤
        Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n)
    (u v f g:ℕ→E→ℝ) (c:ℕ→Fin N×Fin 2→ℝ) {M:ℝ} (hM:0≤M)
    (hf:∀n,ContinuousOn (f n) (closure Ω)) (hg:∀n,ContinuousOn (g n) (closure Ω))
    (hu:∀n,ContinuousOn (u n) (closure Ω)) (hv:∀n,ContinuousOn (v n) (closure Ω))
    (hval:∀n x,x∈Ω→|u n x|+|v n x|≤M)
    (hpstar:Tendsto (fun n=>p n*(
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))) atTop (𝓝 0))
    (hσ:0<σ)
    (hsep:∀η∈K,∀i j,i≠j→Disjoint (ball (η i) (4*ρ)) (ball (η j) (4*ρ)))
    (hPu:∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
      (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n))
    (hPv:∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
      (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n))
    (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2)
    (hf1:∀n,ContDiffOn ℝ 1 (f n) Ω) (hg1:∀n,ContDiffOn ℝ 1 (g n) Ω)
    (hcut : ∀s,3*ρ ≤ s → χ s=0)
    (horth:∀n (i:Fin N) (j:Fin 2),(∫x in Ω,
      translationTestingWeight χ (Real.exp (-(p n*concentrationRate (κ n)+(z n i).1)))
        (ξ n i) j x*(u n x+v n x))=0) :
    ∃φ:ℕ→ℕ,StrictMono φ ∧
      ∀ε>0,∀ᶠn in atTop,∀x∈Ω,|u (φ n) x|+|v (φ n) x|<ε := by
  obtain ⟨κ₀,hκ₀,τ,hτ,hκlim⟩:=isCompact_Icc.tendsto_subseq hκI
  obtain ⟨ψ,hψ,hzero⟩:=actual_projected_small_data_subsequence hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear
    (p∘τ) (κ∘τ) (hpl.comp hτ.tendsto_atTop) (fun n=>hκI (τ n))
    (fun n=>hp (τ n)) (fun n=>hq (τ n)) (ξ∘τ) (fun n=>hξ (τ n))
    (z∘τ) (RU∘τ) (RV∘τ) (fun n=>hz (τ n)) (fun n=>hspec (τ n))
    (fun n=>hmatch (τ n)) (fun n=>herr (τ n)) (fun n=>hrem (τ n))
    (u∘τ) (v∘τ) (f∘τ) (g∘τ) (c∘τ) hM (fun n=>hf (τ n)) (fun n=>hg (τ n))
    (fun n=>hu (τ n)) (fun n=>hv (τ n)) (fun n=>hval (τ n))
    (hpstar.comp hτ.tendsto_atTop)
    hσ (hk₀.trans_le hκ₀.1) hκlim hsep (fun n=>hPu (τ n)) (fun n=>hPv (τ n))
    hη hη1 hηm (fun n=>hf1 (τ n)) (fun n=>hg1 (τ n)) hcut (fun n=>horth (τ n))
  exact ⟨τ∘ψ,hτ.comp hψ,hzero⟩

end PlanarArxiv.Construction
