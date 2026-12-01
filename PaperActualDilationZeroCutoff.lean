import PaperActualCommonMassDecayCutoff
import PaperActualFullSourceLogMoments
import LinearActualCenterLimits
import LinearCenterDilationElimination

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

/-- Every common dilation coefficient of the actual projected sequence is zero.
All moving traces, logarithmic moments, finite-p weights, center values and
weighted mass limits are supplied by the actual same-subsequence theorems. -/
theorem actual_common_dilation_coefficients_zero_cutoff {N:ℕ} {Ω:Set E}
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
    ∀i:Fin N,b i=0 := by
  let W:=fun n=>residualWeight σ
    (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)
  have hf0 (n:ℕ):0 ≤ starGauge Ω (W n) (f n) :=
    (continuous_datum_starGauge hb (hf n)
      (fun x _=>(residualWeight_bounds σ _ _ (fun _=>Real.exp_pos _) x).1)).2.1
  have hg0 (n:ℕ):0 ≤ starGauge Ω (W n) (g n) :=
    (continuous_datum_starGauge hb (hg n)
      (fun x _=>(residualWeight_bounds σ _ _ (fun _=>Real.exp_pos _) x).1)).2.1
  have hp0 (n:ℕ):0<p n := zero_lt_one.trans (hp n)
  have hpf:Tendsto (fun n=>p n*starGauge Ω (W n) (f n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>mul_nonneg (hp0 n).le (hf0 n)) _ hpstar
    intro n
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hg0 n)) (hp0 n).le
  have hpg:Tendsto (fun n=>p n*starGauge Ω (W n) (g n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>mul_nonneg (hp0 n).le (hg0 n)) _ hpstar
    intro n
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hf0 n)) (hp0 n).le
  have hstar:Tendsto (fun n=>starGauge Ω (W n) (f n)+starGauge Ω (W n) (g n))
      atTop (𝓝 0) := by
    have hh:=hpstar.mul (tendsto_inv_atTop_zero.comp hpl)
    have he:∀a:ℝ,∀n,p n*a*(p n)⁻¹=a := by
      intro a n
      calc
        p n*a*(p n)⁻¹=a*p n*(p n)⁻¹ := by ring
        _=a := mul_inv_cancel_right₀ (hp0 n).ne' a
    simpa only [Function.comp_def,he,zero_mul,W] using hh
  obtain ⟨q,_hq0,hql,htrace⟩:=actual_common_dilation_moving_trace_zero hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear p κ hpl hκI hp hq ξ hξ
    z RU RV hz hspec hmatch herr hrem u v f g c hM hf hg hu hv hval hstar hc
    hσ hκ₀ hκl hsep hφ hlim hdil hξ₀ hξlim hPu hPv
  have hmass:=actual_common_dilation_weighted_mass_decay_cutoff hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear p κ hpl hκI hp hq ξ hξ
    z RU RV hz hspec hmatch herr hrem u v f g c hM hf hg hu hv hval hpstar hc
    hσ hκ₀ hκl hsep hφ hlim hdil hξ₀ hξlim hPu hPv hη hη1 hηm hf1 hg1 hcut
  have hlarge:∀ᶠn in atTop,2<p n ∧ 2<κ n*p n := by
    filter_upwards [hpl.eventually (eventually_gt_atTop (max 2 (2/k₀)))] with n hn
    have hpn:(2/k₀)<p n := (le_max_right _ _).trans_lt hn
    have hkp:2<k₀*p n := by nlinarith [(div_lt_iff₀ hk₀).mp hpn]
    exact ⟨(le_max_left _ _).trans_lt hn,hkp.trans_le
      (mul_le_mul_of_nonneg_right (hκI n).1 (hp0 n).le)⟩
  have hBall (n:ℕ) (i:Fin N):closedBall (ξ n i) (3*ρ)⊆Ω :=
    (closedBall_subset_ball (by linarith : 3*ρ<4*ρ)).trans (hinside (ξ n) (hξ n) i)
  have hreg:=hlarge.mono (fun n hn=>actual_projected_C1_data_classical hΩ hb hgraph
    (p n) (κ n) (hp n) (hq n) hn.1 hn.2 (ξ n) (z n) (RU n) (RV n) (hspec n)
    hχ hnear (c n) (hf1 n) (hg1 n) (hf n) (hg n) (hPu n) (hPv n) (hu n) (hv n))
  intro i
  have hlog:=actual_full_source_dilation_log_moments hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
    (p∘φ) (κ∘φ) (hpl.comp hφ.tendsto_atTop) (hκl.comp hφ.tendsto_atTop)
    (fun n=>hκI (φ n)) hκ₀ (fun n=>hp (φ n)) (fun n=>hq (φ n))
    (ξ∘φ) (z∘φ) (RU∘φ) (RV∘φ) (fun n=>hz (φ n)) (fun n=>hspec (φ n))
    (fun n=>hmatch (φ n)) i (fun n=>ball_subset_closedBall.trans (hBall (φ n) i))
    (fun n=>herr (φ n) i) (fun n=>hrem (φ n) i) hσ hχ.continuous hχb
    hcut (fun n=>hsep (ξ (φ n)) (hξ (φ n)))
    (u∘φ) (v∘φ) (f∘φ) (g∘φ) (U i) (V i) (c∘φ) hM
    (fun n=>hu (φ n)) (fun n=>hv (φ n)) (fun n=>hf (φ n)) (fun n=>hg (φ n))
    (fun n x hx=>hval (φ n) x (hBall (φ n) i (ball_subset_closedBall hx)))
    (fun R=>((hlim i).2.2.2.2.2 R).1) (fun R=>((hlim i).2.2.2.2.2 R).2.1)
    (hpf.comp hφ.tendsto_atTop) (hpg.comp hφ.tendsto_atTop) (hc.comp hφ.tendsto_atTop) (hdil i)
  have hweights:=actual_dilation_sphere_weights_limit hJ hk₀ hk hm hH
    (show 0<3*ρ by positivity) (hpl.comp hφ.tendsto_atTop) (hκl.comp hφ.tendsto_atTop)
    (fun n=>hκI (φ n)) hκ₀ (fun n=>(hz (φ n) i).2) (fun n=>(hz (φ n) i).1)
    (fun n=>hp (φ n)) (fun n=>hq (φ n)) (fun n=>ξ (φ n) i)
  have hcenter:=actual_bubble_center_values (hlim i) (hdil i)
  have hregφ:=hφ.tendsto_atTop.eventually hreg
  apply center_green_eliminates_dilation hΩ (show 0<3*ρ by positivity) hκ₀
    (hpl.comp hφ.tendsto_atTop) (hκl.comp hφ.tendsto_atTop)
    (fun n=>hp0 (φ n)) (fun n=>(hz (φ n) i).1)
    (hregφ.mono (fun _ hn=>hn.1)) (hregφ.mono (fun _ hn=>hn.2.1))
    (fun n=>hBall (φ n) i)
    (hregφ.mono (fun n hn x hx=>(hn.2.2 x (hBall (φ n) i hx)).1))
    (hregφ.mono (fun n hn x hx=>(hn.2.2 x (hBall (φ n) i hx)).2))
    hql (fun n θ=>htrace n i θ) hweights.1 hweights.2 hcenter.1 hcenter.2 (hmass i)
  · simpa only [Function.comp_def,add_assoc] using hlog.2.1
  · simpa only [Function.comp_def,add_assoc] using hlog.2.2

end PlanarArxiv.Construction
