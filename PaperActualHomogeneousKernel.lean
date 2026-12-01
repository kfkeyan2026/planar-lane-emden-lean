import PaperActualC1Estimate
import PaperActualSameMultiplierBound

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

/-- At a common parameter threshold the literal homogeneous projected
kernel is zero, including all multiplier coefficients and the entire
closed-domain representative. This is derived from the proved estimates. -/
theorem actual_homogeneous_projected_kernel_zero {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P:ℝ,0<P ∧ ∀d:ActualC1LinearData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K,
      P≤d.p → d.f=(fun _=>0) → d.g=(fun _=>0) →
      EqOn d.u (fun _=>0) (closure Ω) ∧ EqOn d.v (fun _=>0) (closure Ω) ∧ d.c=0 := by
  obtain ⟨P₀,C,hP₀,_hC,hEstimate⟩:=actual_C1_projected_uniform_estimate hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨P₁,D,_hP₁,_hD,hMultiplier⟩:=uniform_actual_same_projection_multiplier_bound (N:=N)
    hΩ hb hgraph hJ hk₀ hk (show 2 < m by linarith) hρ hH hCg hCr
    hσ hη hη1 hηm hχ hnear hχb hcut
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro d hdp hf hg
  have hzero:(∀w:E→ℝ,starGauge Ω w (fun _=>0)=0) := by
    intro w
    simpa only [zero_mul,abs_zero] using starGauge_const_mul Ω w (fun _=>0) 0
  have hsource:d.sourceSize σ=0 := by
    simp only [ActualC1LinearData.sourceSize,hf,hg,hzero,zero_add]
  have he:=(hEstimate d ((le_max_left _ _).trans hdp)).1
  have hval:∀x∈Ω,d.u x=0 ∧ d.v x=0 := by
    intro x hx
    have hs:=he x hx
    rw [hsource,mul_zero] at hs
    have hu0:|d.u x|=0 := by linarith [abs_nonneg (d.u x),abs_nonneg (d.v x)]
    have hv0:|d.v x|=0 := by linarith [abs_nonneg (d.u x),abs_nonneg (d.v x)]
    exact ⟨abs_eq_zero.mp hu0,abs_eq_zero.mp hv0⟩
  have hu0:EqOn d.u (fun _=>0) (closure Ω) :=
    (show EqOn d.u (fun _=>0) Ω from fun x hx=>(hval x hx).1).of_subset_closure d.hu continuousOn_const subset_closure (Subset.refl _)
  have hv0:EqOn d.v (fun _=>0) (closure Ω) :=
    (show EqOn d.v (fun _=>0) Ω from fun x hx=>(hval x hx).2).of_subset_closure d.hv continuousOn_const subset_closure (Subset.refl _)
  have hc:=(hMultiplier d.p d.κ ((le_max_right _ _).trans hdp) d.hκ).2.2
    d.hp d.hq d.ξ d.z d.hz d.RU d.RV d.hspec d.hmatch (hinside d.ξ d.hξ)
    (hsep d.ξ d.hξ) d.herr d.hrem d.u d.v d.f d.g d.c d.hPu d.hPv d.hf d.hg
    0 le_rfl (fun x hx=>by rw [(hval x hx).1,(hval x hx).2]; simp)
  have hc0:(∑j,|d.c j|)≤0 := by
    change (∑j,|d.c j|)≤D*(d.sourceSize σ+_ * (0:ℝ)) at hc
    simpa only [hsource,mul_zero,add_zero] using hc
  refine ⟨hu0,hv0,?_⟩
  funext j
  have hj:|d.c j|≤0 := (Finset.single_le_sum (fun i _=>abs_nonneg (d.c i)) (Finset.mem_univ j)).trans hc0
  exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))

end PlanarArxiv.Construction


