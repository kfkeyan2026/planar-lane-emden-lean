import PaperActualDilationZeroCutoff
import PaperActualCenteredDilation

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

/-- True original orthogonality and small data produce one common
subsequence whose every actual physical inner limit is zero. No inner
limit, dilation representation or concentration-center limit is assumed. -/
theorem actual_projected_common_zero_bubble_limit_cutoff {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ B η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ2:σ≤2) {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤B)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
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
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0))
    (hσ:0<σ) {κ₀:ℝ} (hκ₀:0<κ₀) (hκl:Tendsto κ atTop (𝓝 κ₀))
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
    ∃φ:ℕ→ℕ,StrictMono φ ∧ ∃ξ₀:Fin N→E,ξ₀∈K ∧
      Tendsto (fun n=>ξ (φ n)) atTop (𝓝 ξ₀) ∧
      ∀i,ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ (fun _=>0) (fun _=>0) := by
  have hstar:Tendsto (fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n)) atTop (𝓝 0) := by
    have hh:=hpstar.mul (tendsto_inv_atTop_zero.comp hpl)
    have he:∀a:ℝ,∀n,p n*a*(p n)⁻¹=a := by
      intro a n
      calc
        p n*a*(p n)⁻¹=a*p n*(p n)⁻¹ := by ring
        _=a := mul_inv_cancel_right₀ (ne_of_gt (zero_lt_one.trans (hp n))) a
    simpa only [Function.comp_def,he,zero_mul] using hh
  obtain ⟨φ,hφ,U,V,b,ξ₀,hξ₀,hξlim,hUV⟩:=actual_projected_common_centered_dilation_limit
    hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear
    p κ hpl hκI hp hq ξ hξ z RU RV hz hspec hmatch herr hrem u v f g c hM
    hf hg hu hv hval hstar hc hσ hκ₀ hκl hPu hPv hf1 hg1 horth
  have hξi:∀i,Tendsto (fun n=>ξ (φ n) i) atTop (𝓝 (ξ₀ i)) :=
    fun i=>(tendsto_pi_nhds.mp hξlim) i
  have hzero:=actual_common_dilation_coefficients_zero_cutoff hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear p κ hpl hκI hp hq ξ hξ
    z RU RV hz hspec hmatch herr hrem u v f g c hM hf hg hu hv hval hpstar hc
    hσ hκ₀ hκl hsep hφ (fun i=>(hUV i).1) (fun i=>(hUV i).2) hξ₀ hξi
    hPu hPv hη hη1 hηm hf1 hg1 hcut
  refine ⟨φ,hφ,ξ₀,hξ₀,hξlim,?_⟩
  intro i
  have hU:U i=(fun _=>0) := by
    funext x
    rw [((hUV i).2 x).1,hzero i]
    simp only [mul_zero,zero_mul]
  have hV:V i=(fun _=>0) := by
    funext x
    rw [((hUV i).2 x).2,hzero i]
    simp only [mul_zero,zero_mul]
  simpa only [hU,hV] using (hUV i).1

end PlanarArxiv.Construction
