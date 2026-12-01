import PaperActualCoreSourceMass
import LinearActualAdditiveMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary
open ProjectionCell ProjectedLinear Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Both complete literal projected right-hand sides have signed mass zero
in the fixed core limit, including the actual forcing and multiplier sums. -/
theorem actual_dilation_full_fixed_core_masses {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr κ₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (p κ:ℕ→ℝ) (hp:Tendsto p atTop atTop) (hκ:Tendsto κ atTop (𝓝 κ₀))
    (hκI:∀n,κ n∈Icc k₀ k₁) (hκ₀:0<κ₀)
    (hp1:∀n,1<p n) (hq1:∀n,1<κ n*p n)
    (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ)
    (hz:∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H)
    (hspec:∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
      (ξ n) (z n) (RU n) (RV n))
    (hmatch:∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0)
    (i:Fin N) (hinside:∀n,ball (ξ n i) (3*ρ)⊆Ω)
    (herr:∀n x,x∈ball (ξ n i) (3*ρ)→
      |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
      |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖)
    (hrem:∀n x,x∈ball (ξ n i) (3*ρ)→
      |localRemainderU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n) i x|+
      |localRemainderV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n) i x|≤
        Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n)
    {u v:ℕ→E→ℝ} (hu:∀n,ContinuousOn (u n) (closure Ω)) (hv:∀n,ContinuousOn (v n) (closure Ω))
    {M:ℝ} (hM:0≤M) (hbound:∀n x,x∈Ω→|u n x|+|v n x|≤M)
    {φ:ℕ→ℕ} (hφ:StrictMono φ) {U V:E→ℝ}
    (hlim:ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ U V) {b:ℝ}
    (hdil:∀x,U x=translationCoefficientU κ₀*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ₀*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖) x x))
    {ξ₀:E} (hξ:Tendsto (fun n=>ξ (φ n) i) atTop (𝓝 ξ₀))
    (hcore:ball ξ₀ ρ⊆Ω)
    {σ B:ℝ} (hσ:0<σ) (hσ2:σ≤2) {χ:ℝ→ℝ} (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠr in 𝓝 (0:ℝ),χ r=1) (hχb:∀r,|χ r|≤B)
    (c:ℕ→Fin N×Fin 2→ℝ) (f g:ℕ→E→ℝ)
    (hf:∀n,ContinuousOn (f n) (closure Ω)) (hg:∀n,ContinuousOn (g n) (closure Ω))
    (hstar:Tendsto (fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))
      atTop (𝓝 0))
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0)) :
    Tendsto (fun n=>∫x in ball ξ₀ ρ,
      projectedPotentialU hΩ hb hgraph (p (φ n)) (κ (φ n)) (hp1 (φ n)) (hq1 (φ n))
        (ξ (φ n)) (z (φ n)) (RV (φ n)) x*v (φ n) x+
        (f (φ n) x+matchedMultiplierSource χ (p (φ n)) (κ (φ n))
          (ξ (φ n)) (z (φ n)) (c (φ n)) x)) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫x in ball ξ₀ ρ,
      projectedPotentialV hΩ hb hgraph (p (φ n)) (κ (φ n)) (hp1 (φ n)) (hq1 (φ n))
        (ξ (φ n)) (z (φ n)) (RU (φ n)) x*u (φ n) x+
        (g (φ n) x+matchedMultiplierSource χ (p (φ n)) (κ (φ n))
          (ξ (φ n)) (z (φ n)) (c (φ n)) x)) atTop (𝓝 0) := by
  have hpot:=actual_dilation_fixed_core_source_masses hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
    p κ hp hκ hκI hκ₀ hp1 hq1 ξ z RU RV hz hspec hmatch i hinside herr hrem
    (fun n=>(hu n).mono subset_closure) (fun n=>(hv n).mono subset_closure)
    hM hbound hφ hlim hdil hξ hcore
  let A:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
    (ξ n) (z n) (RV n)
  let B':=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
    (ξ n) (z n) (RU n)
  let F:=fun n x=>f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
  let G:=fun n x=>g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
  have hadd:=actual_additive_sources_L1_zero hΩ.measurableSet hb hσ hσ2 hχ hnear hχb
    p κ ξ z c f g hf hg hstar hc
  have haddcore:=signed_core_integral_zero_of_L1_pair measurableSet_ball hcore hadd.1 hadd.2
  have hAI:∀n,IntegrableOn (fun x=>A n x*v n x) (ball ξ₀ ρ) ∧
      IntegrableOn (fun x=>B' n x*u n x) (ball ξ₀ ρ) := by
    intro n
    have hCU:ContinuousOn (fun x=>∑j,matchedProjectionU hΩ hb hgraph (p n) (κ n)
        (hp1 n) (hq1 n) (ξ n) (z n) (RU n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.1.continuousOn)
    have hCV:ContinuousOn (fun x=>∑j,matchedProjectionV hΩ hb hgraph (p n) (κ n)
        (hp1 n) (hq1 n) (ξ n) (z n) (RV n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.2.1.continuousOn)
    have hAC:ContinuousOn (A n) (closure Ω) :=
      (hCV.rpow_const (fun _ _=>Or.inr (by linarith [hp1 n]))).const_mul (p n)
    have hBC:ContinuousOn (B' n) (closure Ω) :=
      (hCU.rpow_const (fun _ _=>Or.inr (by linarith [hq1 n]))).const_mul (κ n*p n)
    exact ⟨((hAC.mul (hv n)).integrableOn_compact hb.isCompact_closure).mono_set (hcore.trans subset_closure),
      ((hBC.mul (hu n)).integrableOn_compact hb.isCompact_closure).mono_set (hcore.trans subset_closure)⟩
  have hU:=hpot.1.add (haddcore.1.comp hφ.tendsto_atTop)
  have hV:=hpot.2.add (haddcore.2.comp hφ.tendsto_atTop)
  constructor
  · change Tendsto (fun n=>∫x in ball ξ₀ ρ,A (φ n) x*v (φ n) x+F (φ n) x) atTop (𝓝 0)
    have he:∀n,(∫x in ball ξ₀ ρ,A (φ n) x*v (φ n) x+F (φ n) x)=
        (∫x in ball ξ₀ ρ,A (φ n) x*v (φ n) x)+(∫x in ball ξ₀ ρ,F (φ n) x) :=
      fun n=>integral_add (hAI (φ n)).1 ((hadd.1 (φ n)).1.mono_set hcore)
    simpa only [he,add_zero,Function.comp_def] using hU
  · change Tendsto (fun n=>∫x in ball ξ₀ ρ,B' (φ n) x*u (φ n) x+G (φ n) x) atTop (𝓝 0)
    have he:∀n,(∫x in ball ξ₀ ρ,B' (φ n) x*u (φ n) x+G (φ n) x)=
        (∫x in ball ξ₀ ρ,B' (φ n) x*u (φ n) x)+(∫x in ball ξ₀ ρ,G (φ n) x) :=
      fun n=>integral_add (hAI (φ n)).2 ((hadd.1 (φ n)).2.mono_set hcore)
    simpa only [he,add_zero,Function.comp_def] using hV

end PlanarArxiv.Construction
