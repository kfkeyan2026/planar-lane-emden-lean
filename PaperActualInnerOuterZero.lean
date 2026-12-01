import LinearShrinkingCoreZero
import PaperBarrierActualPotential
import LinearClassicalOuterControl
import PaperActualForcedRegularity
import LinearTestingSourceBounds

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

/-- Local zero limits at every literal concentration core imply uniform
zero on the full original domain along the same subsequence. The genuine
projected barrier absorbs the potential; C2 equations and zero outer traces
are derived from the original continuous weak solutions. -/
theorem actual_local_zero_implies_global_zero {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ B:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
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
    (u v f g:ℕ→E→ℝ) (c:ℕ→Fin N×Fin 2→ℝ)
    (hf:∀n,ContinuousOn (f n) (closure Ω)) (hg:∀n,ContinuousOn (g n) (closure Ω))
    (hu:∀n,ContinuousOn (u n) (closure Ω)) (hv:∀n,ContinuousOn (v n) (closure Ω))
    (hstar:Tendsto (fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n)) atTop (𝓝 0))
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0))
    (hPu:∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
      (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n))
    (hPv:∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
      (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n))
    (hσ:0<σ) {φ:ℕ→ℕ} (hφ:StrictMono φ)
    (hf1:∀n,ContDiffOn ℝ 1 (f n) Ω) (hg1:∀n,ContDiffOn ℝ 1 (g n) Ω)
    (hlocal:∀i R,
      TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n) i+
        Real.exp (-(p (φ n)*concentrationRate (κ (φ n))+(z (φ n) i).1)) • y))
        (fun _=>0) atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n) i+
        Real.exp (-(p (φ n)*concentrationRate (κ (φ n))+(z (φ n) i).1)) • y))
        (fun _=>0) atTop (closedBall 0 R)) :
    ∀ε>0,∀ᶠn in atTop,∀x∈Ω,|u (φ n) x|+|v (φ n) x|<ε := by
  obtain ⟨w,R,T,d,P,hR,hT,hd,_hP,hw,_hPw,_hwz,hbar⟩:=
    uniform_actual_projected_barrier hΩ hb hgraph hholder hα hα1 hJ hk₀ hk
      hσ hm hρ hH hCg hCr hK hinside
  let δ:=fun n i=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
  have hδ:∀n i,0<δ n i := fun _ _=>Real.exp_pos _
  let L:=fun n=>starGauge Ω (residualWeight σ (δ n) (ξ n)) (f n)+
    starGauge Ω (residualWeight σ (δ n) (ξ n)) (g n)+512*B*(∑j,|c n j|)
  have hB:0≤B := (abs_nonneg (χ 0)).trans (hχb 0)
  have hL:∀n,0≤L n := by
    intro n
    have hf0:0 ≤ starGauge Ω (residualWeight σ (δ n) (ξ n)) (f n) :=
      (continuous_datum_starGauge hb (hf n) (fun x _=>(residualWeight_bounds σ (δ n) (ξ n) (hδ n) x).1)).2.1
    have hg0:0 ≤ starGauge Ω (residualWeight σ (δ n) (ξ n)) (g n) :=
      (continuous_datum_starGauge hb (hg n) (fun x _=>(residualWeight_bounds σ (δ n) (ξ n) (hδ n) x).1)).2.1
    dsimp [L]
    positivity
  have hL0:Tendsto L atTop (𝓝 0) := by
    simpa only [L,δ,mul_zero,add_zero] using hstar.add (hc.const_mul (512*B))
  have hLd:Tendsto (fun n=>L (φ n)/d) atTop (𝓝 0) := by
    simpa using (hL0.comp hφ.tendsto_atTop).div_const d
  have hlarge:∀ᶠn in atTop,P≤p (φ n) ∧ 2<p (φ n) ∧ 2<κ (φ n)*p (φ n) := by
    filter_upwards [(hpl.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop (max P (max 3 (3/k₀))))] with n hn
    have hnP: P≤p (φ n) := (le_max_left _ _).trans hn
    have hn3: (3:ℝ)≤p (φ n) := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnq: 3/k₀≤p (φ n) := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hq3: (3:ℝ)≤p (φ n)*k₀ := (div_le_iff₀ hk₀).mp hnq
    have hmul:=mul_le_mul_of_nonneg_right (hκI (φ n)).1 (le_of_lt (zero_lt_one.trans (hp (φ n))))
    exact ⟨hnP,by linarith,by nlinarith⟩
  intro ε hε
  let α:=ε/(3*(1+T))
  have hα:0<α := by dsimp [α]; positivity
  have hcore:=local_zero_gives_shrinking_core_zero (δ∘φ) (fun n=>hδ (φ n))
    (ξ∘φ) (u∘φ) (v∘φ) R (fun i=>(hlocal i R).1) (fun i=>(hlocal i R).2) α hα
  filter_upwards [hlarge,hcore,hLd.eventually (gt_mem_nhds hα)] with n hn hcn hln
  obtain ⟨hu2,hv2,hpde⟩:=actual_projected_C1_data_classical hΩ hb hgraph
    (p (φ n)) (κ (φ n)) (hp (φ n)) (hq (φ n)) hn.2.1 hn.2.2
    (ξ (φ n)) (z (φ n)) (RU (φ n)) (RV (φ n)) (hspec (φ n))
    hχ hnear (c (φ n)) (hf1 (φ n)) (hg1 (φ n)) (hf (φ n)) (hg (φ n))
    (hPu (φ n)) (hPv (φ n)) (hu (φ n)) (hv (φ n))
  obtain ⟨hA,hB'⟩:=actual_projected_potentials_contDiff_one hΩ hb hgraph
    (p (φ n)) (κ (φ n)) (hp (φ n)) (hq (φ n)) hn.2.1 hn.2.2
    (ξ (φ n)) (z (φ n)) (RU (φ n)) (RV (φ n)) (hspec (φ n))
  have hQ:ContinuousOn (matchedMultiplierSource χ (p (φ n)) (κ (φ n)) (ξ (φ n)) (z (φ n)) (c (φ n))) (closure Ω) :=
    (matchedMultiplierSource_contDiff hχ hnear _ _ _ _ _).continuous.continuousOn
  have huz:EqOn (u (φ n)) (fun _=>0) (frontier Ω) :=
    (continuous_forcing_weak_solution_C1 hΩ hb hgraph
      ((hA.continuousOn.mul (hv (φ n))).add ((hf (φ n)).add hQ)) (hPu (φ n)) (hu (φ n))).2
  have hvz:EqOn (v (φ n)) (fun _=>0) (frontier Ω) :=
    (continuous_forcing_weak_solution_C1 hΩ hb hgraph
      ((hB'.continuousOn.mul (hu (φ n))).add ((hg (φ n)).add hQ)) (hPv (φ n)) (hv (φ n))).2
  have hnon:=actual_projected_sums_nonnegative hΩ hb hgraph (p (φ n)) (κ (φ n))
    (hp (φ n)) (hq (φ n)) (ξ (φ n)) (z (φ n)) (RU (φ n)) (RV (φ n)) (hspec (φ n))
  have hpotU:∀x∈Ω,0≤projectedPotentialU hΩ hb hgraph (p (φ n)) (κ (φ n))
      (hp (φ n)) (hq (φ n)) (ξ (φ n)) (z (φ n)) (RV (φ n)) x := by
    intro x hx
    exact mul_nonneg (by linarith [hp (φ n)]) (Real.rpow_nonneg (hnon x (subset_closure hx)).2.1 _)
  have hpotV:∀x∈Ω,0≤projectedPotentialV hΩ hb hgraph (p (φ n)) (κ (φ n))
      (hp (φ n)) (hq (φ n)) (ξ (φ n)) (z (φ n)) (RU (φ n)) x := by
    intro x hx
    exact mul_nonneg (by linarith [hq (φ n)]) (Real.rpow_nonneg (hnon x (subset_closure hx)).1 _)
  have hsource:=actual_linear_sources_weighted_bound hb (hf (φ n)) (hg (φ n)) hχb hσ2
    (δ (φ n)) (hδ (φ n)) (ξ (φ n)) (c (φ n))
  have hbn:= (hbar (p (φ n)) (κ (φ n)) hn.1 (hκI (φ n))).2.2
    (hp (φ n)) (hq (φ n)) (ξ (φ n)) (hξ (φ n)) (z (φ n)) (hz (φ n))
    (RU (φ n)) (RV (φ n)) (hspec (φ n)) (hmatch (φ n)) (herr (φ n)) (hrem (φ n))
  have hcmp:=LinearBarrier.classical_outer_control hΩ hb (hu (φ n)) (hv (φ n))
    (fun x hx=>(hu2 x hx).contDiffAt (hΩ.mem_nhds hx))
    (fun x hx=>(hv2 x hx).contDiffAt (hΩ.mem_nhds hx))
    (fun x hx=>⟨huz hx,hvz hx⟩) hw.continuousOn (zero_lt_one.trans_le hR) hT.le hd
    (hL (φ n)) hα.le (hδ (φ n)) (ξ (φ n)) hpotU hpotV
    (fun x hx=>(hpde x hx).1) (fun x hx=>(hpde x hx).2)
    hsource (fun i x _hx hi=>(hcn i x hi).le) hbn
  intro x hx
  have halpha:(1+T)*α=ε/3 := by dsimp [α]; field_simp
  have ht:=mul_lt_mul_of_pos_left hln (by linarith : 0<1+T)
  have hh:=hcmp x hx
  nlinarith

end PlanarArxiv.Construction
