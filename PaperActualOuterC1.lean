import PaperActualSourceEnvelope
import PaperEnvelopeGreen
import PaperActualFullCoreMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For the same actual projected weak-solution pair and the same common
dilation subsequence, the original functions and their true derivatives
converge uniformly to zero on every closed set avoiding the limiting centers.
All source norms, weak signed cancellation and exterior estimates are derived. -/
theorem actual_common_dilation_outer_C1_zero {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ B:ℝ}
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
    (hstar:Tendsto (fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n)) atTop (𝓝 0))
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0))
    (hσ:0<σ) {κ₀:ℝ} (hκ₀:0<κ₀) (hκl:Tendsto κ atTop (𝓝 κ₀))
    (hsep:∀η∈K,∀i j,i≠j→Disjoint (ball (η i) (4*ρ)) (ball (η j) (4*ρ)))
    {φ:ℕ→ℕ} (hφ:StrictMono φ) {U V:Fin N→E→ℝ} {b:Fin N→ℝ}
    (hlim:∀i,ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ (U i) (V i))
    (hdil:∀i x,U i x=translationCoefficientU κ₀*b i*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖) x x) ∧
      V i x=translationCoefficientV κ₀*b i*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖) x x))
    {ξ₀:Fin N→E} (hξ₀:ξ₀∈K) (hξlim:∀i,Tendsto (fun n=>ξ (φ n) i) atTop (𝓝 (ξ₀ i)))
    (hPu:∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
      (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n))
    (hPv:∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
      (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n)) :
    ∀T:Set E,IsClosed T→T⊆closure Ω→(∀i,ξ₀ i∉T)→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,
        |u (φ n) x|+‖fderivWithin ℝ (u (φ n)) (closure Ω) x‖+
        (|v (φ n) x|+‖fderivWithin ℝ (v (φ n)) (closure Ω) x‖)<ε := by
  obtain ⟨hcont,C,hC,a,t,ha,ht,ha0,ht0,hmajor⟩:=actual_full_sources_envelope hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear
    p κ hpl hκI hp hq ξ hξ z RU RV hz hspec hmatch herr hrem
    u v f g c hM hf hg hu hv hval hstar hc
  let F:=fun n x=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
    (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)
  let G:=fun n x=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
    (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)
  let δ:=fun n i=>Real.exp (-(p (φ n)*concentrationRate (κ (φ n))+(z (φ n) i).1))
  have hδ:∀n i,0<δ n i := fun _ _=>Real.exp_pos _
  have hδ0:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0) := fun i=>
    (matching_scale_tendsto hpl hκl hκ₀ (fun n=>(hz n i).1)).comp hφ.tendsto_atTop
  have hins:∀i,ball (ξ₀ i) ρ⊆Ω := fun i=>
    (ball_subset_ball (by linarith : ρ≤4*ρ)).trans (hinside ξ₀ hξ₀ i)
  have hdis:Pairwise (Disjoint on (fun i=>ball (ξ₀ i) ρ)) := by
    intro i j hij
    exact (hsep ξ₀ hξ₀ i j hij).mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  have hmasses:∀i,Tendsto (fun n=>∫x in ball (ξ₀ i) ρ,F (φ n) x) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫x in ball (ξ₀ i) ρ,G (φ n) x) atTop (𝓝 0) := by
    intro i
    exact actual_dilation_full_fixed_core_masses hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
      p κ hpl hκl hκI hκ₀ hp hq ξ z RU RV hz hspec hmatch i
      (fun n=>(ball_subset_ball (by linarith : 3*ρ≤4*ρ)).trans (hinside (ξ n) (hξ n) i))
      (fun n=>herr n i) (fun n=>hrem n i) hu hv hM hval hφ (hlim i) (hdil i)
      (hξlim i) (hins i) hσ hσ2 hχ hnear hχb c f g hf hg hstar hc
  have hmajorφ:=hφ.tendsto_atTop.eventually hmajor
  have hFsmall:=envelope_core_zero_implies_outer_C1 hΩ hb hgraph hm hσ hC.le hρ
    δ hδ hδ0 (ξ∘φ) ξ₀ hξlim hins hdis (fun n=>ha (φ n)) (fun n=>ht (φ n))
    (ha0.comp hφ.tendsto_atTop) (ht0.comp hφ.tendsto_atTop)
    (fun n=>(hcont (φ n)).1)
    (hmajorφ.mono (fun n hn x hx=>(le_add_of_nonneg_right (abs_nonneg (G (φ n) x))).trans (hn x hx)))
    (fun i=>(hmasses i).1) (fun n=>hPu (φ n)) (fun n=>hu (φ n))
  have hGsmall:=envelope_core_zero_implies_outer_C1 hΩ hb hgraph hm hσ hC.le hρ
    δ hδ hδ0 (ξ∘φ) ξ₀ hξlim hins hdis (fun n=>ha (φ n)) (fun n=>ht (φ n))
    (ha0.comp hφ.tendsto_atTop) (ht0.comp hφ.tendsto_atTop)
    (fun n=>(hcont (φ n)).2)
    (hmajorφ.mono (fun n hn x hx=>(le_add_of_nonneg_left (abs_nonneg (F (φ n) x))).trans (hn x hx)))
    (fun i=>(hmasses i).2) (fun n=>hPv (φ n)) (fun n=>hv (φ n))
  intro T hT hTO hTξ ε hε
  filter_upwards [hFsmall T hT hTO hTξ (ε/2) (half_pos hε),
    hGsmall T hT hTO hTξ (ε/2) (half_pos hε)] with n hn hn' x hx
  linarith [hn x hx,hn' x hx]

end PlanarArxiv.Construction
