import PaperActualRescaledSources
import PaperProjectedPotentialConvergence
import PaperActualForcedRegularity
import LinearActualSourceConvergence
import LinearGrowingPhysicalLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One actual projected weak-solution sequence has a common bounded entire
classical limit. Every potential, additive source, multiplier, derivative
and physical scale is the literal manuscript expression. The coefficient
limits and the common rescaled RHS bound are proved inside this theorem. -/
theorem actual_projected_bubble_limit {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ B:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ:0≤2+σ) (hσ2:σ≤2) {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤B)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) :
    ∃P:ℝ,0<P ∧ ∀ (p κ:ℕ→ℝ) (κ₀:ℝ),
      Tendsto p atTop atTop → Tendsto κ atTop (𝓝 κ₀) → 0<κ₀ →
      (∀n,κ n∈Icc k₀ k₁) → (∀n,P≤p n) →
      ∀ (hp:∀n,1<p n) (hq:∀n,1<κ n*p n),
      ∀ (ξ:ℕ→Fin N→E), (∀n,ξ n∈K) →
      ∀ (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ),
      (∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H) →
      (∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp n) (hq n)
        (ξ n) (z n) (RU n) (RV n)) →
      (∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0) →
      (∀n i x,x∈ball (ξ n i) (3*ρ) →
        |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
        |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖) →
      (∀n i x,x∈ball (ξ n i) (3*ρ) →
        |localRemainderU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) i x|+
        |localRemainderV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) i x|≤
          Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n) →
      ∀(u v f g:ℕ→E→ℝ) (c:ℕ→Fin N×Fin 2→ℝ) (M:ℝ),0≤M →
      (∀n,ContDiffOn ℝ 1 (f n) Ω) → (∀n,ContDiffOn ℝ 1 (g n) Ω) →
      (∀n,ContinuousOn (f n) (closure Ω)) → (∀n,ContinuousOn (g n) (closure Ω)) →
      (∀n,ContinuousOn (u n) (closure Ω)) → (∀n,ContinuousOn (v n) (closure Ω)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
        (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
        (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n)) →
      (∀n x,x∈Ω→|u n x|+|v n x|≤M) →
      Tendsto (fun n=>
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))
        atTop (𝓝 0) → Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0) →
      ∀i:Fin N,
      let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
      ∃U V:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
        (∀x,|U x|+|V x|≤M) ∧
        (∀x,-Laplacian.laplacian U x=translationCoefficientU κ₀/translationCoefficientV κ₀*
          Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖x‖)*V x) ∧
        (∀x,-Laplacian.laplacian V x=translationCoefficientV κ₀/translationCoefficientU κ₀*
          Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖x‖)*U x) ∧
        ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n) i+δ (φ n)•y)) U atTop (closedBall 0 R) ∧
          TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n) i+δ (φ n)•y)) V atTop (closedBall 0 R) ∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>u (φ n) (ξ (φ n) i+δ (φ n)•y)))
            (fderiv ℝ U) atTop (closedBall 0 R) ∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>v (φ n) (ξ (φ n) i+δ (φ n)•y)))
            (fderiv ℝ V) atTop (closedBall 0 R) := by
  obtain ⟨P,C,hP,hC,hRHS⟩:=uniform_actual_rescaled_sources hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm
    hρ hH hCg hCr hK hinside hσ hσ2 hχb
  refine ⟨P,hP,?_⟩
  intro p κ κ₀ hpl hκl hκ₀ hκI hpP hp hq ξ hξ z RU RV hz hspec hmatch herr hrem
    u v f g c M hM hf hg hfc hgc huc hvc hu hv hval hstar hc i
  dsimp only
  let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
  let A:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n)
  let B':=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n)
  let F:=fun n x=>f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
  let G:=fun n x=>g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x
  have hp2:∀n,2<p n := fun n=>(hRHS (p n) (κ n) (hpP n) (hκI n)).1
  have hq2:∀n,2<κ n*p n := fun n=>(hRHS (p n) (κ n) (hpP n) (hκI n)).2.1
  have hreg:∀n,ContDiffOn ℝ 2 (u n) Ω ∧ ContDiffOn ℝ 2 (v n) Ω ∧
      ∀x∈Ω,-Laplacian.laplacian (u n) x=A n x*v n x+F n x ∧
        -Laplacian.laplacian (v n) x=B' n x*u n x+G n x := fun n=>
    actual_projected_C1_data_classical hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (hp2 n) (hq2 n)
      (ξ n) (z n) (RU n) (RV n) (hspec n) hχ hnear (c n)
      (hf n) (hg n) (hfc n) (hgc n) (hu n) (hv n) (huc n) (hvc n)
  have hcoeff:∀n,ContinuousOn (A n) Ω ∧ ContinuousOn (B' n) Ω := by
    intro n
    obtain ⟨ha,hb'⟩:=actual_projected_potentials_contDiff_one hΩ hb hgraph (p n) (κ n) (hp n) (hq n)
      (hp2 n) (hq2 n) (ξ n) (z n) (RU n) (RV n) (hspec n)
    exact ⟨ha.continuousOn.mono subset_closure,hb'.continuousOn.mono subset_closure⟩
  have hFC:∀n,ContinuousOn (F n) Ω := fun n=>(hfc n).mono subset_closure |>.add
    (matchedMultiplierSource_contDiff hχ hnear (p n) (κ n) (ξ n) (z n) (c n)).continuous.continuousOn
  have hGC:∀n,ContinuousOn (G n) Ω := fun n=>(hgc n).mono subset_closure |>.add
    (matchedMultiplierSource_contDiff hχ hnear (p n) (κ n) (ξ n) (z n) (c n)).continuous.continuousOn
  let S:=fun n=>
    starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
    starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n)+∑j,|c n j|
  have hSl:Tendsto S atTop (𝓝 0) := by simpa only [add_zero] using hstar.add hc
  obtain ⟨L,hL⟩:=hSl.bddAbove_range
  let D:=C*(M+|L|+1)
  have hD:0≤D := by dsimp [D]; positivity
  have hsrc:∀n x,x∈Ω→(δ n)^2*(|A n x*v n x+F n x|+|B' n x*u n x+G n x|)≤D := by
    intro n x hx
    have hh0 := (hRHS (p n) (κ n) (hpP n) (hκI n)).2.2 (hp n) (hq n) (ξ n) (hξ n)
        (z n) (hz n) (RU n) (RV n) (hspec n) (hmatch n) (herr n) (hrem n)
        (f n) (g n) (hfc n) (hgc n) (u n) (v n) M hM (hval n) (c n) i x hx
    have hh: (δ n)^2*(|A n x*v n x+F n x|+|B' n x*u n x+G n x|)≤C*(M+S n) := by
      simpa only [δ,A,B',F,G,S,add_assoc] using hh0
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hhL:S n≤L := hL ⟨n,rfl⟩
    have hLa:=le_abs_self L
    linarith
  have hi:∀n,ball (ξ n i) ρ⊆Ω := fun n=>
    (ball_subset_ball (by linarith : ρ≤4*ρ)).trans (hinside (ξ n) (hξ n) i)
  have hδ:Tendsto δ atTop (𝓝 0) := matching_scale_tendsto hpl hκl hκ₀ (fun n=>(hz n i).1)
  have hpot:=fun R=>actual_projected_potentials_tendsto_locally_uniform hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr p κ hpl hκl hκI hκ₀ hp hq ξ z RU RV hz hspec hmatch i hi
    (fun n x hx=>herr n i x (ball_subset_ball (by linarith) hx))
    (fun n x hx=>hrem n i x (ball_subset_ball (by linarith) hx)) R
  have hadd:=fun R=>actual_rescaled_sources_tendsto_zero hb hρ hσ hσ2 hχb
    p κ hpl hκl hκ₀ (fun n=>(hp n).le.trans' zero_le_one) (fun n=>hk₀.trans_le (hκI n).1)
    ξ z c f g hfc hgc (fun n j=>(hz n j).1) i hi hstar hc R
  exact growing_physical_canonical_pair (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
    hρ hM hD u v A B' F G (fun n=>ξ n i) δ (fun _=>Real.exp_pos _) hδ hi
    (fun n=>(hreg n).1) (fun n=>(hreg n).2.1) (fun n=>(hcoeff n).1) (fun n=>(hcoeff n).2)
    hFC hGC (fun n=>(hreg n).2.2) hval hsrc
    (fun R=>(hpot R).1) (fun R=>(hpot R).2) (fun R=>(hadd R).1) (fun R=>(hadd R).2)

end PlanarArxiv.Construction
