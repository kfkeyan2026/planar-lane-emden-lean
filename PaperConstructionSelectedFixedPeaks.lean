import PaperConstructionFixedPeakLeadingLog
import PaperConstructionSelectedLocalPeaks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped Topology ContDiff BoundedContinuousFunction NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The manuscript's fixed, limiting-center peak balls and leading logarithmic
height corrections, for the already selected actual family. -/
structure SelectedFixedLocalPeaks {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (ξstar:Fin N→E) : Prop where
  leading_log_rate : ∃Q C:ℝ,P≤Q ∧ 0<C ∧ ∀p hp,Q≤p→∀κ:Icc k₀ k₁,∀i:Fin N,
    let t:=(κ,Ξ p hp κ)
    ∃xU xV:E,
      CoreLocalPeak ((A p hp).correctedU t) (ξstar i) ρ xU ∧
      CoreLocalPeak ((A p hp).correctedV t) (ξstar i) ρ xV ∧
      |(A p hp).correctedU t xU-Real.exp (1/(1+(κ:ℝ)))*(1-Real.log p/((κ:ℝ)*p))|+
      |(A p hp).correctedV t xV-Real.exp ((κ:ℝ)/(1+(κ:ℝ)))*(1-Real.log p/p)|≤C/p

theorem actual_selected_fixed_local_peaks {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0<α₀) (hα₀1:α₀<1)
    {k₀ k₁ m l u ρ H Cg η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hη:0<η) (hM:0<M)
    (hK:IsCompact K) (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (A:(p:ℝ)→P≤p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (ξstar:Fin N→E)
    (hconv:∀ε>0,∃Q:ℝ,P≤Q ∧∀p hp,Q≤p→∀κ,‖(Ξ p hp κ:Fin N→E)-ξstar‖<ε) :
    SelectedFixedLocalPeaks A Ξ ξstar := by
  obtain ⟨Q,C,_hQ,hC,hpeak⟩ := actual_family_fixed_ball_peak_leading_log_rate
    (Cc:=Cc) (χ:=χ) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hη hM hK hinside hsep
  obtain ⟨Qc,hPQc,hclose⟩ := hconv (ρ/2) (by positivity)
  refine ⟨max Q Qc,C,hPQc.trans (le_max_right _ _),hC,?_⟩
  intro p hp hpQ κ i t
  have hc:‖ξstar i-((A p hp).d t).ξ i‖≤ρ/2 := by
    have hi:‖(Ξ p hp κ:Fin N→E) i-ξstar i‖<ρ/2 :=
      (norm_le_pi_norm ((Ξ p hp κ:Fin N→E)-ξstar) i).trans_lt
        (hclose p hp ((le_max_right _ _).trans hpQ) κ)
    simpa only [t,(A p hp).hdx,norm_sub_rev] using hi.le
  obtain ⟨xU,hxU,xV,hxV,hlocU,hlocV,hmaxU,hmaxV,herr⟩ :=
    hpeak p ((le_max_left _ _).trans hpQ) (A p hp) t i (ξstar i) hc
  refine ⟨xU,xV,⟨hxU,hlocU,hmaxU⟩,⟨hxV,hlocV,hmaxV⟩,?_⟩
  simpa only [t,(A p hp).hdk] using herr

end PlanarArxiv.Construction
