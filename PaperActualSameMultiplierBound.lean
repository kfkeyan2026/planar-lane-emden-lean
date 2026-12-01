import PaperResidualActualPotentialIntegral
import PaperMatchedTestingIdentity
import LinearMatchedTestingIdentity
import LinearRadialCutoffGeometry
import LinearCutoffDiscrepancy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform multiplier control for the supplied literal projection data.
The actual local discrepancy integral is derived for the same z, RU and RV;
no replacement matching branch or projected representatives are selected. -/
theorem uniform_actual_same_projection_multiplier_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hσ:0<σ) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχb:∀s,|χ s|≤1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→2<p ∧ 2<κ*p ∧
      ∀hp:1<p,∀hq:1<κ*p,∀ξ:Fin N→E,∀z:Fin N→ℝ×ℝ,
      (∀j,|(z j).1|≤H ∧ |(z j).2|≤H)→∀RU RV:Fin N→E→ℝ,
      ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV→
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ z=0→
      (∀i,ball (ξ i) (4*ρ)⊆Ω)→
      (∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))→
      (∀i x,x∈ball (ξ i) (3*ρ)→
        |actualErrorU hΩ hb hgraph p κ ξ z i x|+
        |actualErrorV hΩ hb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖)→
      (∀i x,x∈ball (ξ i) (3*ρ)→
        |localRemainderU hΩ hb hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hb hgraph p κ hp hq ξ z RV i x|≤
          Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)→
      ∀u v f g:E→ℝ,∀c:Fin N×Fin 2→ℝ,
      IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
        (f x+matchedMultiplierSource χ p κ ξ z c x)) u→
      IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
        (g x+matchedMultiplierSource χ p κ ξ z c x)) v→
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      ∀M:ℝ,0≤M→(∀x∈Ω,|u x|+|v x|≤M)→
      let δ:=fun i=>Real.exp (-(p*concentrationRate κ+(z i).1))
      (∑j,|c j|)≤C*(starGauge Ω (residualWeight σ δ ξ) f+
        starGauge Ω (residualWeight σ δ ξ) g+(Real.exp (-(p*concentrationRate κ)))^η*M) := by
  obtain ⟨P₀,D,hP₀,hD,hPot⟩:=uniform_actual_potential_integral (n:=N)
    hΩ hb hgraph hJ hk₀ hk hm hη hη1 hηm (show 0≤3*ρ by positivity) hH hCg hCr
  obtain ⟨P₁,C,_hP₁,hC,hMain⟩:=uniform_multiplier_from_potential_integrals (n:=N)
    hΩ hb hJ hk₀ hk hm hH hσ hη1.le hD.le hχ hnear hχb hcut
  refine ⟨max P₀ (max P₁ (max 3 (3/k₀))),C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀:P₀≤p := (le_max_left _ _).trans hpP
  have hp₁:P₁≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hlarge:max 3 (3/k₀)≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  have hp3:(3:ℝ)≤p := (le_max_left _ _).trans hlarge
  have hq3:(3:ℝ)≤p*k₀ := (div_le_iff₀ hk₀).mp ((le_max_right _ _).trans hlarge)
  have hmul:=mul_le_mul_of_nonneg_right hκ.1 (by linarith : 0≤p)
  have hp2:2<p := by linarith
  have hq2:2<κ*p := by nlinarith
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ z hz RU RV hspec hmatch hinside hsep herr hrem u v f g c hu hv hf hg M hM hval
  have hclosed:∀i,closedBall (ξ i) (3*ρ)⊆Ω := fun i=>
    (closedBall_subset_ball (by linarith : 3*ρ<4*ρ)).trans (hinside i)
  have hball:∀i,ball (ξ i) (3*ρ)⊆Ω := fun i=>ball_subset_closedBall.trans (hclosed i)
  have hdis:Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))) := by
    intro i j hij
    exact (hsep i j hij).mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  have hcg:=fun i=>actual_radial_cutoff_geometry hχ hnear hcut (ξ i) (hclosed i)
  have hpot:∀i:Fin N,
      let a:=matchedProfile p κ (z i).2 hp hq
      let Lp:=p*concentrationRate κ+(z i).1
      let F:=fun x=>|χ ‖x-ξ i‖| *
        (|physicalPotentialDifferenceU a Lp (ξ i)
          (projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU) x|+
         |physicalPotentialDifferenceV a Lp (ξ i)
          (projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV) x|)
      IntegrableOn F Ω ∧ (∫x in Ω,F x)≤D*(Real.exp (-(p*concentrationRate κ)))^η := by
    intro i
    have hi:=(hPot p κ hp₀ hκ).2.2 hp hq ξ z hz RU RV hspec hmatch i (hball i) (herr i) (hrem i)
    have hc:Continuous (fun x:E=>χ ‖x-ξ i‖) := by fun_prop
    have hzero:∀x:E,x∉ball (ξ i) (3*ρ)→χ ‖x-ξ i‖=0 := by
      intro x hx
      apply hcut
      simpa only [mem_ball,dist_eq_norm,not_lt] using hx
    obtain ⟨hint,hbound⟩:=cutoff_core_integral_bound (Ω:=Ω) measurableSet_ball hi.1
      (fun x _=>add_nonneg (abs_nonneg _) (abs_nonneg _)) hc (fun x=>hχb ‖x-ξ i‖) hzero
    dsimp only
    simp_rw [matched_physical_potential_discrepancy]
    refine ⟨hint,hbound.trans ?_⟩
    simpa only [one_mul] using hi.2
  apply hMain p κ hp₁ hκ hp2 hq2 (fun i=>(z i).2) (fun i=>(z i).1)
    (fun i=>(hz i).2) (fun i=>(hz i).1) (fun i=>matchedProfile p κ (z i).2 hp hq)
    ξ hball hdis (fun i=>(hcg i).2.2.1) (fun i=>(hcg i).2.2.2)
    _ _ u v f g c ?_ ?_ hf hg hpot M hM hval
  · simpa only [add_assoc,matched_physical_multiplier_source] using hu
  · simpa only [add_assoc,matched_physical_multiplier_source] using hv

end PlanarArxiv.Construction
