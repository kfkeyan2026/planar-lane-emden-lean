import PaperProjectedPotentialConvergence
import PaperActualCommonDilation
import LinearCorePotentialProduct
import LinearPhysicalDilationMass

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

/-- The literal projected-potential source densities have vanishing signed
mass in each fixed interior core around a limiting center, along the same
selected bubble subsequence. All local majorants and coefficient limits are
proved from the original matching and projection data. -/
theorem actual_dilation_fixed_core_source_masses {N:ℕ} {Ω:Set E}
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
    {u v:ℕ→E→ℝ} (hu:∀n,ContinuousOn (u n) Ω) (hv:∀n,ContinuousOn (v n) Ω)
    {M:ℝ} (hM:0≤M) (hbound:∀n x,x∈Ω→|u n x|+|v n x|≤M)
    {φ:ℕ→ℕ} (hφ:StrictMono φ) {U V:E→ℝ}
    (hlim:ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ U V) {b:ℝ}
    (hdil:∀x,U x=translationCoefficientU κ₀*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ₀*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖) x x))
    {ξ₀:E} (hξ:Tendsto (fun n=>ξ (φ n) i) atTop (𝓝 ξ₀))
    (hcore:ball ξ₀ ρ⊆Ω) :
    Tendsto (fun n=>∫x in ball ξ₀ ρ,
      projectedPotentialU hΩ hb hgraph (p (φ n)) (κ (φ n)) (hp1 (φ n)) (hq1 (φ n))
        (ξ (φ n)) (z (φ n)) (RV (φ n)) x*v (φ n) x) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫x in ball ξ₀ ρ,
      projectedPotentialV hΩ hb hgraph (p (φ n)) (κ (φ n)) (hp1 (φ n)) (hq1 (φ n))
        (ξ (φ n)) (z (φ n)) (RU (φ n)) x*u (φ n) x) atTop (𝓝 0) := by
  let A:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
    (ξ n) (z n) (RV n)
  let B:=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
    (ξ n) (z n) (RU n)
  let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
  have hδ:∀n,0<δ n := fun _=>Real.exp_pos _
  have hδ0:Tendsto δ atTop (𝓝 0) := matching_scale_tendsto hp hκ hκ₀ (fun n=>(hz n i).1)
  have hcont:∀n,ContinuousOn (A n) Ω ∧ ContinuousOn (B n) Ω := by
    intro n
    have hCU:ContinuousOn (fun x=>∑j,matchedProjectionU hΩ hb hgraph (p n) (κ n)
        (hp1 n) (hq1 n) (ξ n) (z n) (RU n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.1.continuousOn)
    have hCV:ContinuousOn (fun x=>∑j,matchedProjectionV hΩ hb hgraph (p n) (κ n)
        (hp1 n) (hq1 n) (ξ n) (z n) (RV n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.2.1.continuousOn)
    exact ⟨((hCV.rpow_const (fun _ _=>Or.inr (by linarith [hp1 n]))).const_mul (p n)).mono subset_closure,
      ((hCU.rpow_const (fun _ _=>Or.inr (by linarith [hq1 n]))).const_mul (κ n*p n)).mono subset_closure⟩
  obtain ⟨P,C,_hP,hC,hpot⟩:=uniform_actual_local_potential (n:=N) hΩ hb hgraph hJ hk₀ hk hm
    (show 0≤3*ρ by positivity) hH hCg hCr
  have hAB:∀ᶠn in atTop,∀x,x∈Ω→x∈ball (ξ n i) (3*ρ)→
      (δ n)^2*|A n x|≤C*(1+‖x-ξ n i‖/δ n)^(-m) ∧
      (δ n)^2*|B n x|≤C*(1+‖x-ξ n i‖/δ n)^(-m) := by
    filter_upwards [hp.eventually (eventually_ge_atTop P)] with n hn
    intro x hx hlocal
    have hnon:=actual_projected_sums_nonnegative hΩ hb hgraph (p n) (κ n)
      (hp1 n) (hq1 n) (ξ n) (z n) (RU n) (RV n) (hspec n) x (subset_closure hx)
    have hAn:0≤A n x := mul_nonneg (by linarith [hp1 n]) (Real.rpow_nonneg hnon.2.1 _)
    have hBn:0≤B n x := mul_nonneg (by linarith [hq1 n]) (Real.rpow_nonneg hnon.1 _)
    have hh:(δ n)^2*(A n x+B n x)≤C*(1+‖x-ξ n i‖/δ n)^(-m) := by
      simpa only [δ,A,B,projectedPotentialU,projectedPotentialV,div_eq_mul_inv,mul_comm (‖x-ξ n i‖)] using
        ((hpot (p n) (κ n) hn (hκI n)).2.2 (hp1 n) (hq1 n) (ξ n) (z n) (hz n)
          (RU n) (RV n) (hspec n) (hmatch n) i x hx hlocal (herr n x hlocal) (hrem n x hlocal)).2
    rw [abs_of_nonneg hAn,abs_of_nonneg hBn]
    constructor
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hBn) (sq_nonneg _)).trans hh
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hAn) (sq_nonneg _)).trans hh
  have hABφ:=hφ.tendsto_atTop.eventually hAB
  have hcoef:=fun R=>actual_projected_potentials_tendsto_locally_uniform hΩ hb hgraph
    hJ hk₀ hk hm (show 0<3*ρ by positivity) hH hCg hCr p κ hp hκ hκI hκ₀ hp1 hq1
    ξ z RU RV hz hspec hmatch i hinside herr hrem R
  have hpoint (y:E) : y∈closedBall (0:E) ‖y‖ := by simp
  have hAl:∀y,Tendsto (fun n=>(δ (φ n))^2*A (φ n) (ξ (φ n) i+δ (φ n) • y))
      atTop (𝓝 (translationCoefficientU κ₀/translationCoefficientV κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖))) := by
    intro y
    exact ((hcoef ‖y‖).1.tendsto_at (hpoint y)).comp hφ.tendsto_atTop
  have hBl:∀y,Tendsto (fun n=>(δ (φ n))^2*B (φ n) (ξ (φ n) i+δ (φ n) • y))
      atTop (𝓝 (translationCoefficientV κ₀/translationCoefficientU κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖))) := by
    intro y
    exact ((hcoef ‖y‖).2.tendsto_at (hpoint y)).comp hφ.tendsto_atTop
  have hmass:=physical_dilation_source_masses_zero hκ₀ hdil
  have hUlim:=fixed_core_potential_product_limit hρ hm hC.le hM
    (fun n=>hδ (φ n)) (hδ0.comp hφ.tendsto_atTop) hξ hcore
    (fun n=>(hcont (φ n)).1) (fun n=>hv (φ n))
    (fun n x hx=>(le_add_of_nonneg_left (abs_nonneg _)).trans (hbound (φ n) x hx))
    (hABφ.mono (fun _ hn x hx hl=>(hn x hx hl).1)) hAl
    (fun y=>(hlim.2.2.2.2.2 ‖y‖).2.1.tendsto_at (hpoint y))
  have hVlim:=fixed_core_potential_product_limit hρ hm hC.le hM
    (fun n=>hδ (φ n)) (hδ0.comp hφ.tendsto_atTop) hξ hcore
    (fun n=>(hcont (φ n)).2) (fun n=>hu (φ n))
    (fun n x hx=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hbound (φ n) x hx))
    (hABφ.mono (fun _ hn x hx hl=>(hn x hx hl).2)) hBl
    (fun y=>(hlim.2.2.2.2.2 ‖y‖).1.tendsto_at (hpoint y))
  exact ⟨by simpa only [hmass.1.2] using hUlim, by simpa only [hmass.2.2] using hVlim⟩

end PlanarArxiv.Construction
