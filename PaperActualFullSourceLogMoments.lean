import PaperActualCoreLogMoments
import LinearCoreLogSourceBound
import LinearPhysicalDilationLogMoments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectionCell ProjectedLinear Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For the same actual matched projections and the same locally converging
physical pair, the full two right-hand sides have the explicit logarithmic
moments of their common dilation. The additive data and all multipliers
are removed by their proved logarithmic estimates, not by an assumed moment limit. -/
theorem actual_full_source_dilation_log_moments {N:ℕ} {Ω:Set E}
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

    {σ B:ℝ} (hσ:0<σ) {χ:ℝ→ℝ} (hχ:Continuous χ) (hB:∀r,|χ r|≤B)
    (hcut:∀r,3*ρ≤r→χ r=0)
    (hsep:∀n j k,j≠k→Disjoint (ball (ξ n j) (4*ρ)) (ball (ξ n k) (4*ρ)))
    (φ ψ h₁ h₂:ℕ→E→ℝ) (U V:E→ℝ) (c:ℕ→Fin N×Fin 2→ℝ)
    {M γ:ℝ} (hM:0≤M)
    (hφ:∀n,ContinuousOn (φ n) (closure Ω)) (hψ:∀n,ContinuousOn (ψ n) (closure Ω))
    (h₁c:∀n,ContinuousOn (h₁ n) (closure Ω)) (h₂c:∀n,ContinuousOn (h₂ n) (closure Ω))
    (hbound:∀n x,x∈ball (ξ n i) (3*ρ)→|φ n x|+|ψ n x|≤M)
    (hφlim:∀R:ℝ,TendstoUniformlyOn
      (fun n y=>φ n (ξ n i+Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))•y))
      U atTop (closedBall 0 R))
    (hψlim:∀R:ℝ,TendstoUniformlyOn
      (fun n y=>ψ n (ξ n i+Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))•y))
      V atTop (closedBall 0 R))
    (h₁s:Tendsto (fun n=>p n*starGauge Ω
      (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (h₁ n))
      atTop (𝓝 0))
    (h₂s:Tendsto (fun n=>p n*starGauge Ω
      (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (h₂ n))
      atTop (𝓝 0))
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0))
    (hdil:∀x,
      U x=translationCoefficientU κ₀*γ*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ₀*γ*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖) x x)) :
    let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
    let AU:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n)
    let AV:=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n)
    let F₁:=fun n x=>AU n x*ψ n x+h₁ n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
    let F₂:=fun n x=>AV n x*φ n x+h₂ n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
    (∀ᶠn in atTop,IntegrableOn (fun x=>Real.log (‖x-ξ n i‖/δ n)*F₁ n x) (ball (ξ n i) (3*ρ)) ∧
      IntegrableOn (fun x=>Real.log (‖x-ξ n i‖/δ n)*F₂ n x) (ball (ξ n i) (3*ρ))) ∧
    Tendsto (fun n=>∫x in ball (ξ n i) (3*ρ),Real.log (‖x-ξ n i‖/δ n)*F₁ n x) atTop
      (𝓝 (-(2*Real.pi)*translationCoefficientU κ₀*γ*radialA κ₀)) ∧
    Tendsto (fun n=>∫x in ball (ξ n i) (3*ρ),Real.log (‖x-ξ n i‖/δ n)*F₂ n x) atTop
      (𝓝 (-(2*Real.pi)*translationCoefficientV κ₀*γ*radialB κ₀)) := by
  dsimp only
  have hρ3:0<3*ρ := by positivity
  have hφb (n:ℕ) (x:E) (hx:x∈ball (ξ n i) (3*ρ)):|φ n x|≤M :=
    (le_add_of_nonneg_right (abs_nonneg (ψ n x))).trans (hbound n x hx)
  have hψb (n:ℕ) (x:E) (hx:x∈ball (ξ n i) (3*ρ)):|ψ n x|≤M :=
    (le_add_of_nonneg_left (abs_nonneg (φ n x))).trans (hbound n x hx)
  have hψmom:=actual_projected_log_moments_converge hΩ hb hgraph hJ hk₀ hk hm hρ3 hH hCg hCr
    p κ hp hκ hκI hκ₀ hp1 hq1 ξ z RU RV hz hspec hmatch i hinside herr hrem ψ V hM
    (fun n=>(hψ n).mono ((hinside n).trans subset_closure)) hψb hψlim
  have hφmom:=actual_projected_log_moments_converge hΩ hb hgraph hJ hk₀ hk hm hρ3 hH hCg hCr
    p κ hp hκ hκI hκ₀ hp1 hq1 ξ z RU RV hz hspec hmatch i hinside herr hrem φ U hM
    (fun n=>(hφ n).mono ((hinside n).trans subset_closure)) hφb hφlim
  dsimp only at hψmom hφmom
  have hS₁:=actual_core_log_source_tendsto_zero hb hρ hH hσ hχ hB hcut p κ
    (fun n=>(hp1 n).le) (fun n=>hk₀.trans_le (hκI n).1) ξ z c (fun n j=>(hz n j).1)
    hsep i hinside h₁ h₁c h₁s hc
  have hS₂:=actual_core_log_source_tendsto_zero hb hρ hH hσ hχ hB hcut p κ
    (fun n=>(hp1 n).le) (fun n=>hk₀.trans_le (hκI n).1) ξ z c (fun n j=>(hz n j).1)
    hsep i hinside h₂ h₂c h₂s hc
  have hd:=physical_dilation_source_log_moments hκ₀ hdil
  dsimp only at hd
  have hVA := hd.1.2
  have hUB := hd.2.2
  simp only [←mul_assoc] at hVA hUB
  have hTA:=hψmom.2.2.2.1
  have hTB:=hφmom.2.2.2.2
  simp only [←mul_assoc] at hTA hTB
  rw [hVA] at hTA
  rw [hUB] at hTB
  have hIA:=hψmom.1.mono (fun n hn=>hn.1)
  have hIB:=hφmom.1.mono (fun n hn=>hn.2)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hIA,hIB] with n hnA hnB
    constructor
    · convert! hnA.add (hS₁.1 n) using 1
      funext x
      simp only [Pi.add_apply]
      ring
    · convert! hnB.add (hS₂.1 n) using 1
      funext x
      simp only [Pi.add_apply]
      ring
  · have ht:=hTA.add hS₁.2
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [hIA] with n hn
    rw [←integral_add hn (hS₁.1 n)]
    congr 1
    funext x
    ring
  · have ht:=hTB.add hS₂.2
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [hIB] with n hn
    rw [←integral_add hn (hS₂.1 n)]
    congr 1
    funext x
    ring

end PlanarArxiv.Construction
