import PaperNormalizedData
import PaperActualSystemScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An actual bounded nonzero pair is normalized together with all its
forcing and multiplier data. Every geometric and projected datum remains
the supplied one, and the original source norm scales by exactly 1/M. -/
theorem normalized_projected_data_of_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (p κ:ℝ) (hκ:κ∈Icc k₀ k₁) (hp:1<p) (hq:1<κ*p)
    (ξ:Fin N→E) (hξ:ξ∈K) (z:Fin N→ℝ×ℝ) (RU RV:Fin N→E→ℝ)
    (hz:∀j,|(z j).1|≤H ∧ |(z j).2|≤H)
    (hspec:ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV)
    (hmatch:matchingSystem p κ (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ z=0)
    (herr:∀i x,x∈ball (ξ i) (3*ρ)→
      |actualErrorU hΩ hb hgraph p κ ξ z i x|+
      |actualErrorV hΩ hb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖)
    (hrem:∀i x,x∈ball (ξ i) (3*ρ)→
      |localRemainderU hΩ hb hgraph p κ hp hq ξ z RU i x|+
      |localRemainderV hΩ hb hgraph p κ hp hq ξ z RV i x|≤
        Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)
    (u v f g:E→ℝ) (c:Fin N×Fin 2→ℝ)
    (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    (hu:ContinuousOn u (closure Ω)) (hv:ContinuousOn v (closure Ω))
    (hf1:ContDiffOn ℝ 1 f Ω) (hg1:ContDiffOn ℝ 1 g Ω)
    (hPu:IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
      (f x+matchedMultiplierSource χ p κ ξ z c x)) u)
    (hPv:IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
      (g x+matchedMultiplierSource χ p κ ξ z c x)) v)
    (horth:∀(i:Fin N) (j:Fin 2),(∫x in Ω,
      translationTestingWeight χ (Real.exp (-(p*concentrationRate κ+(z i).1)))
        (ξ i) j x*(u x+v x))=0)
    {M:ℝ} (hM:0<M) (hval:∀x∈Ω,|u x|+|v x|≤M)
    (hwitness:∃x∈Ω,M/2≤|u x|+|v x|) (σ:ℝ) :
    ∃d:NormalizedProjectedData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K,
      d.p=p ∧ d.sourceSize σ=(
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p*concentrationRate κ+(z j).1))) ξ) f+
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p*concentrationRate κ+(z j).1))) ξ) g)/M ∧
      d.κ=κ ∧ d.ξ=ξ ∧ d.z=z ∧ d.RU=RU ∧ d.RV=RV ∧
      d.u=(fun x=>u x/M) ∧ d.v=(fun x=>v x/M) ∧
      d.f=(fun x=>f x/M) ∧ d.g=(fun x=>g x/M) ∧ d.c=(fun j=>c j/M) := by
  have hnorm:∀x,|M⁻¹*u x|+|M⁻¹*v x|=(|u x|+|v x|)/M := by
    intro x
    rw [pair_abs_const_mul,abs_of_pos (inv_pos.mpr hM)]
    ring
  obtain ⟨hPu',hPv'⟩:=actual_projected_system_const_mul hΩ hb hgraph p κ hp hq ξ z
    RU RV χ c u v f g hPu hPv M⁻¹
  let d:NormalizedProjectedData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K := {
    p:=p,κ:=κ,hκ:=hκ,hp:=hp,hq:=hq,ξ:=ξ,hξ:=hξ,z:=z,RU:=RU,RV:=RV,
    hz:=hz,hspec:=hspec,hmatch:=hmatch,herr:=herr,hrem:=hrem,
    u:=fun x=>M⁻¹*u x,v:=fun x=>M⁻¹*v x,
    f:=fun x=>M⁻¹*f x,g:=fun x=>M⁻¹*g x,c:=fun j=>M⁻¹*c j,
    hf:=continuousOn_const.mul hf,hg:=continuousOn_const.mul hg,
    hu:=continuousOn_const.mul hu,hv:=continuousOn_const.mul hv,
    hf1:=contDiffOn_const.mul hf1,hg1:=contDiffOn_const.mul hg1,
    hval:=by
      intro x hx
      rw [hnorm]
      exact (div_le_iff₀ hM).mpr (by simpa using hval x hx),
    hnonzero:=by
      obtain ⟨x,hx,hxv⟩:=hwitness
      refine ⟨x,hx,?_⟩
      rw [hnorm]
      exact (le_div_iff₀ hM).mpr (by linarith),
    hPu:=hPu',hPv:=hPv',
    horth:=actual_finite_orthogonality_const_mul Ω χ
      (fun j=>Real.exp (-(p*concentrationRate κ+(z j).1))) ξ u v horth M⁻¹ }
  refine ⟨d,rfl,?_,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · dsimp only [NormalizedProjectedData.sourceSize,d]
    rw [starGauge_const_mul,starGauge_const_mul,abs_of_pos (inv_pos.mpr hM)]
    ring
  all_goals funext x; simp only [d,div_eq_mul_inv,mul_comm]

end PlanarArxiv.Construction
