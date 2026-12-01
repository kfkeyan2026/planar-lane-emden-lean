import LinearActualAdditiveMass
import LinearSourceEnvelope
import PaperActualC1LinearData
import PaperResidualGlobalPotential
import PaperResidualExteriorUniformRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two full manuscript sources have a genuine global concentration
envelope, derived from actual projections and matching errors. -/
theorem actual_full_sources_envelope {N:ℕ} {Ω:Set E}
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
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0)) :
    let F:=fun n x=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
      (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)
    let G:=fun n x=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
      (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)
    (∀n,ContinuousOn (F n) (closure Ω) ∧ ContinuousOn (G n) (closure Ω)) ∧
    ∃C:ℝ,0<C ∧ ∃a t:ℕ→ℝ,(∀n,0≤a n) ∧ (∀n,0≤t n) ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ᶠn in atTop,∀x∈Ω,|F n x|+|G n x|≤
        C*(∑i,potentialBubbleTail m (Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))) (ξ n i) x)+
        a n*residualWeight σ (fun i=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))) (ξ n) x+t n := by
  dsimp only
  let A:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n)
  let B':=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n)
  let δ:=fun n i=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
  let w:=fun n=>residualWeight σ (δ n) (ξ n)
  let S:=fun n=>starGauge Ω (w n) (f n)+starGauge Ω (w n) (g n)+512*B*(∑j,|c n j|)
  have hcont:∀n,ContinuousOn (A n) (closure Ω) ∧ ContinuousOn (B' n) (closure Ω) := by
    intro n
    have hCU:ContinuousOn (fun x=>∑j,matchedProjectionU hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RU n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.1.continuousOn)
    have hCV:ContinuousOn (fun x=>∑j,matchedProjectionV hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RV n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.2.1.continuousOn)
    exact ⟨(hCV.rpow_const (fun _ _=>Or.inr (by linarith [hp n]))).const_mul (p n),
      (hCU.rpow_const (fun _ _=>Or.inr (by linarith [hq n]))).const_mul (κ n*p n)⟩
  refine ⟨fun n=>⟨((hcont n).1.mul (hv n)).add ((hf n).add
      (matchedMultiplierSource_contDiff hχ hnear (p n) (κ n) (ξ n) (z n) (c n)).continuous.continuousOn),
    ((hcont n).2.mul (hu n)).add ((hg n).add
      (matchedMultiplierSource_contDiff hχ hnear (p n) (κ n) (ξ n) (z n) (c n)).continuous.continuousOn)⟩,?_⟩
  obtain ⟨P,C,_hP,hC,hpot⟩:=uniform_actual_global_potential (n:=N) hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
  obtain ⟨Q,_hQ,hout⟩:=uniform_actual_exterior_remainder (n:=N) (M:=0) hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hH le_rfl hK hinside
  have hB:0≤B := (abs_nonneg (χ 0)).trans (hχb 0)
  have hSn:∀n,0≤S n := by
    intro n
    have hsf : 0 ≤ starGauge Ω (w n) (f n) := (continuous_datum_starGauge hb (hf n)
      (fun x _=>(residualWeight_bounds σ (δ n) (ξ n) (fun _=>Real.exp_pos _) x).1)).2.1
    have hsg : 0 ≤ starGauge Ω (w n) (g n) := (continuous_datum_starGauge hb (hg n)
      (fun x _=>(residualWeight_bounds σ (δ n) (ξ n) (fun _=>Real.exp_pos _) x).1)).2.1
    dsimp [S]
    positivity
  refine ⟨M*C+1,by positivity,S,fun n=>M*Real.exp (-p n),hSn,fun n=>mul_nonneg hM (Real.exp_pos _).le,?_,?_,?_⟩
  · simpa only [S,w,δ,mul_zero,add_zero] using hstar.add (hc.const_mul (512*B))
  · simpa only [mul_zero,Function.comp_def] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpl)).const_mul M
  · filter_upwards [hpl.eventually (eventually_ge_atTop (max P Q))] with n hn
    have hpotn:∀x∈Ω,A n x+B' n x≤C*(∑i,potentialBubbleTail m (δ n i) (ξ n i) x)+Real.exp (-p n) := by
      intro x hx
      have hh:=(hpot (p n) (κ n) ((le_max_left _ _).trans hn) (hκI n)).2.2
        (hp n) (hq n) (ξ n) (z n) (hz n) (RU n) (RV n) (hspec n) (hmatch n) (herr n) (hrem n) x hx
      have he:=((hout (p n) (κ n) ((le_max_right _ _).trans hn) (hκI n)).2.2
        (hp n) (hq n) (ξ n) (hξ n) (z n) (RU n) (RV n) (hz n) (hspec n)).2.2.2 x
      have he':projectedExteriorRemainder hΩ hb hgraph (p n) (κ n) ρ (hp n) (hq n) (ξ n) (z n) (RU n) (RV n) x≤Real.exp (-p n) := by
        simpa only [Real.rpow_zero,one_mul] using he.2.1
      exact hh.trans (add_le_add le_rfl he')
    intro x hx
    have hnpos:=actual_projected_sums_nonnegative hΩ hb hgraph (p n) (κ n) (hp n) (hq n)
      (ξ n) (z n) (RU n) (RV n) (hspec n) x (subset_closure hx)
    have hAn:0≤A n x := mul_nonneg (by linarith [hp n]) (Real.rpow_nonneg hnpos.2.1 _)
    have hBn:0≤B' n x := mul_nonneg (by linarith [hq n]) (Real.rpow_nonneg hnpos.1 _)
    have hmain:|A n x*v n x|+|B' n x*u n x|≤M*(A n x+B' n x) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hAn,abs_of_nonneg hBn]
      have huM:|u n x|≤M := (le_add_of_nonneg_right (abs_nonneg _)).trans (hval n x hx)
      have hvM:|v n x|≤M := (le_add_of_nonneg_left (abs_nonneg _)).trans (hval n x hx)
      nlinarith [mul_le_mul_of_nonneg_left huM hBn,mul_le_mul_of_nonneg_left hvM hAn]
    have hadd:=actual_linear_sources_weighted_bound hb (hf n) (hg n) hχb hσ2
      (δ n) (fun _=>Real.exp_pos _) (ξ n) (c n) x hx
    have hsum:0≤∑i,potentialBubbleTail m (δ n i) (ξ n i) x := Finset.sum_nonneg
      (fun i _=>by have hd:0<δ n i:=Real.exp_pos _; dsimp [potentialBubbleTail]; positivity)
    have hpotM:=mul_le_mul_of_nonneg_left (hpotn x hx) hM
    have habs:=add_le_add (abs_add_le (A n x*v n x) (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x))
      (abs_add_le (B' n x*u n x) (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x))
    change |A n x*v n x+(f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)|+
      |B' n x*u n x+(g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)|≤_
    change |f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x|+
      |g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x|≤S n*w n x at hadd
    nlinarith

end PlanarArxiv.Construction
