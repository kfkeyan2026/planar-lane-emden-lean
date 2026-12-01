import PaperNonlinearFiniteCutoffEstimates
import PaperNonlinearActualCutoffGeometry
import PaperNonlinearExteriorBackgroundLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal BigOperators
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen ProjectionWeak
open BoundaryGeometry.HolderGeometry DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

/-- The actual projected background, truncated only inside the cores,
has its full closed-domain value Holder norm of order 1/p. -/
theorem actual_truncated_background_holder {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hne:Ω.Nonempty)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0<α₀) (hα₀1:α₀<1) (hα:0<α) (hα1:α<1) (hle:α≤α₀)
    {k₀ k₁ m l u ρ H Cg Cr r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hρ:0 < ρ) (hH:0 ≤ H) (hr:0 < r) (hrρ:r ≤ ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p →
      ∃U V:BoundedHolderSpace (X:=closure Ω) (F:=ℝ) α,
        (∀x:closure Ω,U x=finiteExteriorCutoff d.ξ r hr x*d.sumU x) ∧
        (∀x:closure Ω,V x=finiteExteriorCutoff d.ξ r hr x*d.sumV x) ∧
        ‖U‖+‖V‖≤C/d.p := by
  let D:PlanarPDE.Domain:=⟨Ω,hΩ,hb.isCompact_closure,hne⟩
  obtain ⟨A,hA,hcut⟩:=finite_cutoff_poisson_estimates D N hholder hα hα1 hle hr
  obtain ⟨P,B,hP,hB,hbase⟩:=actual_background_exterior_laplacian_small hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH (show 0<r/16 by positivity) hK hinside
  refine ⟨P,2*A*B,hP,by positivity,?_⟩
  intro d hp
  obtain ⟨hU,hV,hUz,hVz,_hval,hbound⟩:=hbase d hp
  obtain ⟨hball,hsep'⟩:=original_configuration_cutoff_geometry hρ hr hrρ (hinside d.ξ d.hξ) (hsep d.ξ d.hξ)
  let f:E→ℝ:=fun x=>∑i,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^d.p
  let g:E→ℝ:=fun x=>∑i,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^(d.κ*d.p)
  have hf:ContinuousOn f (closure Ω):=continuousOn_finsetSum _ (fun i _=>
    (((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).2.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [d.hp]))).continuousOn)
  have hg':ContinuousOn g (closure Ω):=continuousOn_finsetSum _ (fun i _=>
    (((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).1.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [d.hq]))).continuousOn)
  have he:=actual_projected_sum_equations hΩ hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV
    (fun i=>⟨(d.hspec i).1,(d.hspec i).2.1,(d.hspec i).2.2.1,(d.hspec i).2.2.2.1⟩)
  have hp0:0<d.p := by linarith [d.hp]
  have hM:0≤B/d.p := div_nonneg hB.le hp0.le
  have hbu (x:E) (hx:x∈Ω) (hfar:∀i,r/16≤dist x (d.ξ i)) :
      |d.sumU x|+|Laplacian.laplacian d.sumU x|≤B/d.p := by
    have hh:=hbound x hx (fun i=>by simpa only [dist_eq_norm] using hfar i)
    nlinarith only [hh,abs_nonneg (d.sumV x),abs_nonneg (Laplacian.laplacian d.sumV x)]
  have hbv (x:E) (hx:x∈Ω) (hfar:∀i,r/16≤dist x (d.ξ i)) :
      |d.sumV x|+|Laplacian.laplacian d.sumV x|≤B/d.p := by
    have hh:=hbound x hx (fun i=>by simpa only [dist_eq_norm] using hfar i)
    nlinarith only [hh,abs_nonneg (d.sumU x),abs_nonneg (Laplacian.laplacian d.sumU x)]
  obtain ⟨U,hUe,hUn⟩:=(hcut d.ξ hball hsep' f d.sumU hf (hU.of_le (by norm_num)) hUz
    (hU.mono subset_closure) (fun x hx=>(he x hx).1) (B/d.p) hM hbu).1
  obtain ⟨V,hVe,hVn⟩:=(hcut d.ξ hball hsep' g d.sumV hg' (hV.of_le (by norm_num)) hVz
    (hV.mono subset_closure) (fun x hx=>(he x hx).2) (B/d.p) hM hbv).1
  refine ⟨U,V,hUe,hVe,?_⟩
  have hh:=add_le_add hUn hVn
  calc
    _ ≤ A*(B/d.p)+A*(B/d.p) := hh
    _ = _ := by ring

end PlanarArxiv.Construction
