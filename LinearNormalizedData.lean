import LinearActualCompactSmallData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A literal original projected weak solution with a normalized pointwise
bound and a nonzero witness. No estimate or asymptotic conclusion is a field. -/
structure NormalizedProjectedData {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (k₀ k₁ ρ H Cg Cr m:ℝ) (χ:ℝ→ℝ) (K:Set (Fin N→E)) where
  p : ℝ
  κ : ℝ
  hκ : κ∈Icc k₀ k₁
  hp : 1<p
  hq : 1<κ*p
  ξ : Fin N→E
  hξ : ξ∈K
  z : Fin N→ℝ×ℝ
  RU : Fin N→E→ℝ
  RV : Fin N→E→ℝ
  hz : ∀j,|(z j).1|≤H ∧ |(z j).2|≤H
  hspec : ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV
  hmatch : matchingSystem p κ (canonicalRobin hΩ hb hgraph)
    (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ z=0
  herr : ∀i x,x∈ball (ξ i) (3*ρ)→
    |actualErrorU hΩ hb hgraph p κ ξ z i x|+
    |actualErrorV hΩ hb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖
  hrem : ∀i x,x∈ball (ξ i) (3*ρ)→
    |localRemainderU hΩ hb hgraph p κ hp hq ξ z RU i x|+
    |localRemainderV hΩ hb hgraph p κ hp hq ξ z RV i x|≤
      Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  u : E→ℝ
  v : E→ℝ
  f : E→ℝ
  g : E→ℝ
  c : Fin N×Fin 2→ℝ
  hf : ContinuousOn f (closure Ω)
  hg : ContinuousOn g (closure Ω)
  hu : ContinuousOn u (closure Ω)
  hv : ContinuousOn v (closure Ω)
  hf1 : ContDiffOn ℝ 1 f Ω
  hg1 : ContDiffOn ℝ 1 g Ω
  hval : ∀x∈Ω,|u x|+|v x|≤1
  hnonzero : ∃x∈Ω,1/2≤|u x|+|v x|
  hPu : IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
    (f x+matchedMultiplierSource χ p κ ξ z c x)) u
  hPv : IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
    (g x+matchedMultiplierSource χ p κ ξ z c x)) v
  horth : ∀(i:Fin N) (j:Fin 2),(∫x in Ω,
    translationTestingWeight χ (Real.exp (-(p*concentrationRate κ+(z i).1)))
      (ξ i) j x*(u x+v x))=0

namespace NormalizedProjectedData
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {χ:ℝ→ℝ} {K:Set (Fin N→E)}

def sourceSize (d:NormalizedProjectedData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K) (σ:ℝ) : ℝ :=
  starGauge Ω (residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ) d.f+
  starGauge Ω (residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ) d.g

theorem sourceSize_nonneg (d:NormalizedProjectedData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K)
    (σ:ℝ) : 0≤d.sourceSize σ :=
  add_nonneg
    (continuous_datum_starGauge hb d.hf
      (fun x _=>(residualWeight_bounds σ _ _ (fun _=>Real.exp_pos _) x).1)).2.1
    (continuous_datum_starGauge hb d.hg
      (fun x _=>(residualWeight_bounds σ _ _ (fun _=>Real.exp_pos _) x).1)).2.1
end NormalizedProjectedData

/-- A common quantitative threshold follows from the actual proved
compactness contradiction, uniformly over all literal normalized data. -/
theorem normalized_projected_uniform_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:NormalizedProjectedData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K,
      P≤d.p → 1≤C*d.p*d.sourceSize σ := by
  classical
  by_contra h
  push Not at h
  have hex (n:ℕ):∃d:NormalizedProjectedData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K,
      (n:ℝ)+1≤d.p ∧ ((n:ℝ)+1)*d.p*d.sourceSize σ<1 :=
    h ((n:ℝ)+1) ((n:ℝ)+1) (by positivity) (by positivity)
  choose d hdp hsmall using hex
  have hp:Tendsto (fun n=>(d n).p) atTop atTop :=
    tendsto_atTop_mono (fun n=>(by linarith [hdp n] : (n:ℝ)≤(d n).p))
      tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0) := by
    have hn:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _=>by linarith) tendsto_natCast_atTop_atTop
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hsrc:Tendsto (fun n=>(d n).p*(d n).sourceSize σ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>mul_nonneg (by linarith [(d n).hp]) ((d n).sourceSize_nonneg σ))
      (fun n=>?_) hinv
    apply le_of_lt
    apply (lt_div_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    nlinarith only [hsmall n]
  obtain ⟨φ,_hφ,hzero⟩:=actual_projected_compact_small_data_subsequence hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hσ2 hχb hχ hnear
    (fun n=>(d n).p) (fun n=>(d n).κ) hp (fun n=>(d n).hκ)
    (fun n=>(d n).hp) (fun n=>(d n).hq) (fun n=>(d n).ξ) (fun n=>(d n).hξ)
    (fun n=>(d n).z) (fun n=>(d n).RU) (fun n=>(d n).RV) (fun n=>(d n).hz)
    (fun n=>(d n).hspec) (fun n=>(d n).hmatch) (fun n=>(d n).herr) (fun n=>(d n).hrem)
    (fun n=>(d n).u) (fun n=>(d n).v) (fun n=>(d n).f) (fun n=>(d n).g) (fun n=>(d n).c)
    (by norm_num : (0:ℝ)≤1) (fun n=>(d n).hf) (fun n=>(d n).hg)
    (fun n=>(d n).hu) (fun n=>(d n).hv) (fun n=>(d n).hval) hsrc
    hσ hsep (fun n=>(d n).hPu) (fun n=>(d n).hPv) hη hη1 hηm
    (fun n=>(d n).hf1) (fun n=>(d n).hg1) hcut (fun n=>(d n).horth)
  obtain ⟨n,hn⟩:=(hzero (1/2) (by norm_num)).exists
  obtain ⟨x,hx,hxv⟩:=(d (φ n)).hnonzero
  exact (not_lt_of_ge hxv) (hn x hx)

end RadialPower.LinearInverse
