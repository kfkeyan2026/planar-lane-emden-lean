import PaperActualMovingTrace
import PaperActualWeightedMassDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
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

/-- On the same actual common dilation subsequence, every literal weighted
full-source mass is o(1/p). The moving-circle trace is constructed, and the
uniform large-p threshold is removed by a finite shift before returning to
the original common subsequence. The cutoff may be supported in radius 3 rho,
which includes the original manuscript cutoff supported in radius 2 rho. -/
theorem actual_common_dilation_weighted_mass_decay_cutoff {N:ℕ} {Ω:Set E}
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
      (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n))
    (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2)
    (hf1:∀n,ContDiffOn ℝ 1 (f n) Ω) (hg1:∀n,ContDiffOn ℝ 1 (g n) Ω)
    (hcut : ∀s,3*ρ ≤ s → χ s=0) :
    ∀i:Fin N,
      let A:=fun n=>projectedPotentialU hΩ hb hgraph (p (φ n)) (κ (φ n))
        (hp (φ n)) (hq (φ n)) (ξ (φ n)) (z (φ n)) (RV (φ n))
      let B:=fun n=>projectedPotentialV hΩ hb hgraph (p (φ n)) (κ (φ n))
        (hp (φ n)) (hq (φ n)) (ξ (φ n)) (z (φ n)) (RU (φ n))
      let Q:=fun n=>matchedMultiplierSource χ (p (φ n)) (κ (φ n)) (ξ (φ n)) (z (φ n)) (c (φ n))
      let Su:=fun n=>matchedDilationU (p (φ n)) (κ (φ n)) (hp (φ n)) (hq (φ n))
        (z (φ n) i).2 (z (φ n) i).1 (ξ (φ n) i)
      let Sv:=fun n=>matchedDilationV (p (φ n)) (κ (φ n)) (hp (φ n)) (hq (φ n))
        (z (φ n) i).2 (z (φ n) i).1 (ξ (φ n) i)
      Tendsto (fun n=>p (φ n)*(Sv n (physicalCircle (ξ (φ n) i) (3*ρ) 0)*
        (∫x in ball (ξ (φ n) i) (3*ρ),A n x*v (φ n) x+(f (φ n) x+Q n x))+
        Su n (physicalCircle (ξ (φ n) i) (3*ρ) 0)*
        (∫x in ball (ξ (φ n) i) (3*ρ),B n x*u (φ n) x+(g (φ n) x+Q n x))))
        atTop (𝓝 0) := by
  have hstar:Tendsto (fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n)) atTop (𝓝 0) := by
    have hh:=hpstar.mul (tendsto_inv_atTop_zero.comp hpl)
    have he:∀a:ℝ,∀n,p n*a*(p n)⁻¹=a := by
      intro a n
      calc
        p n*a*(p n)⁻¹ = a*p n*(p n)⁻¹ := by ring
        _ = a := mul_inv_cancel_right₀ (ne_of_gt (zero_lt_one.trans (hp n))) a
    simpa only [Function.comp_def,he,zero_mul] using hh
  obtain ⟨q,hq0,hql,htrace⟩:=actual_common_dilation_moving_trace_zero hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear p κ hpl hκI hp hq ξ hξ
    z RU RV hz hspec hmatch herr hrem u v f g c hM hf hg hu hv hval hstar hc
    hσ hκ₀ hκl hsep hφ hlim hdil hξ₀ hξlim hPu hPv
  obtain ⟨P,_hP,hMass⟩:=actual_projected_weighted_mass_decay (N:=N)
    hΩ hb hgraph hJ hk₀ hk hm (show 0<3*ρ by positivity) hH hCg hCr hη hη1 hηm hσ
  have hlarge:∀ᶠn in atTop,P≤p (φ n) := (hpl.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop P)
  obtain ⟨n₀,hn₀⟩:=eventually_atTop.mp hlarge
  let ψ:=fun n=>φ (n+n₀)
  have hψ:Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat n₀)
  have hpP:∀n,P≤p (ψ n) := fun n=>hn₀ (n+n₀) (by omega)
  have hBall:∀n i,closedBall (ξ n i) (3*ρ)⊆Ω := by
    intro n i
    exact (closedBall_subset_ball (by linarith : 3*ρ<4*ρ)).trans (hinside (ξ n) (hξ n) i)
  have hdis:∀n i j,j≠i→Disjoint (closedBall (ξ n i) (3*ρ)) (ball (ξ n j) (3*ρ)) := by
    intro n i j hji
    exact (hsep (ξ n) (hξ n) i j hji.symm).mono
      (closedBall_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  intro i
  dsimp only
  have hh:=hMass (p∘ψ) (κ∘ψ) κ₀ (hpl.comp hψ) (hκl.comp hψ) hκ₀
    (fun n=>hκI (ψ n)) hpP (fun n=>hp (ψ n)) (fun n=>hq (ψ n))
    (ξ∘ψ) (z∘ψ) (fun n=>hz (ψ n)) (RU∘ψ) (RV∘ψ)
    (fun n=>hspec (ψ n)) (fun n=>hmatch (ψ n)) i (fun n=>hBall (ψ n) i)
    (fun n=>herr (ψ n) i) (fun n=>hrem (ψ n) i) χ hχ hnear (3*ρ) hcut
    (fun n=>hdis (ψ n) i) (c∘ψ) (u∘ψ) (v∘ψ) (f∘ψ) (g∘ψ)
    (fun n=>hf1 (ψ n)) (fun n=>hg1 (ψ n)) (fun n=>hf (ψ n)) (fun n=>hg (ψ n))
    (fun n=>hu (ψ n)) (fun n=>hv (ψ n)) (fun n=>hPu (ψ n)) (fun n=>hPv (ψ n))
    M hM (fun n=>hval (ψ n)) (fun n=>q (n+n₀)) (fun n=>hq0 (n+n₀))
    (hql.comp (tendsto_add_atTop_nat n₀)) (fun n θ=>htrace (n+n₀) i θ)
    (hpstar.comp hψ)
  exact (tendsto_add_atTop_iff_nat n₀).mp hh

end PlanarArxiv.Construction
