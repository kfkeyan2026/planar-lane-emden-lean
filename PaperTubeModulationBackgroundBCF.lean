import TubeModulationGramEquiv
import PaperTubeModulationBackgroundParameterData
import PaperCorrectionActualFamilyGerm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Residual.Spatial Matching ConstructedNondegenerate
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
  {K:Set (Fin N→E)}

theorem background_bcf_transport_pair_bound
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (Z:(Fin N→E)→Fin N→ℝ×ℝ) (RU RV:(Fin N→E)→Fin N→E→ℝ)
    (hUbase:EqOn (fun x=>∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RU d.ξ) j x) d.sumU Ω)
    (hVbase:EqOn (fun x=>∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RV d.ξ) j x) d.sumV Ω)
    (ζ χ:ℝ→ℝ) (i:Fin N) (k:Fin 2) {σ η Cd:ℝ}
    (BU BV:ℝ→closure Ω→ᵇℝ) (DBU DBV:closure Ω→ᵇℝ)
    (hBU:HasDerivAt BU DBU 0) (hBV:HasDerivAt BV DBV 0)
    (hvalues:∀ᶠt in 𝓝 (0:ℝ),let ξ:=d.ξ+t • configurationCoordinateDirection i k;
      ∀x:closure Ω,
      BU t x=(∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RU ξ) j x) ∧
      BV t x=(∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RV ξ) j x))
    (hdata:TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq Z RU RV ζ d.ξ
      (configurationCoordinateDirection i k) χ m σ η Cd) :
    ∀x∈Ω,|closedDatumExtension DBU x+ζ ‖x-d.ξ i‖*coordinatePartial d.sumU k x|+
      |closedDatumExtension DBV x+ζ ‖x-d.ξ i‖*coordinatePartial d.sumV k x|≤Cd/d.p := by
  let U:=fun ξ x=>∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RU ξ) j x
  let V:=fun ξ x=>∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RV ξ) j x
  have hU:∀ᶠt in 𝓝 (0:ℝ),EqOn (U (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (BU t)) Ω := by
    filter_upwards [hvalues] with t ht
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (ht ⟨x,subset_closure hx⟩).1.symm
  have hV:∀ᶠt in 𝓝 (0:ℝ),EqOn (V (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (BV t)) Ω := by
    filter_upwards [hvalues] with t ht
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (ht ⟨x,subset_closure hx⟩).2.symm
  obtain ⟨hu,hv,_hr,_hs⟩:=actual_background_residual_C1 d
  intro x hx
  have hDU:=bcf_coordinate_transport_hasDerivAt hΩ BU DBU hBU U d.ξ ζ i k hU (hu.congr hUbase) hx
  have hDV:=bcf_coordinate_transport_hasDerivAt hΩ BV DBV hBV V d.ξ ζ i k hV (hv.congr hVbase) hx
  have heU:fderiv ℝ (U d.ξ) x=fderiv ℝ d.sumU x:=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy=>hUbase hy))
  have heV:fderiv ℝ (V d.ξ) x=fderiv ℝ d.sumV x:=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy=>hVbase hy))
  have hh:=(transport_data_forcing_pointwise hdata).1 x hx
  change |deriv (fun t=>U (d.ξ+t • configurationCoordinateDirection i k)
      (x+t • configurationTransportVelocity ζ d.ξ (configurationCoordinateDirection i k) x)) 0|+
    |deriv (fun t=>V (d.ξ+t • configurationCoordinateDirection i k)
      (x+t • configurationTransportVelocity ζ d.ξ (configurationCoordinateDirection i k) x)) 0|≤Cd/d.p at hh
  rw [hDU.deriv,hDV.deriv] at hh
  simp only [classicalPartial,heU,heV] at hh
  exact hh

/-- The ordinary derivative record is constructed from the genuine BCF
parameter derivative and the actual projection identity on a neighbourhood.
Both derivative components are exactly those of the same map B. -/
theorem background_parameter_data_of_bcf_germ
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (B:(Fin N→E)→(closure Ω→ᵇℝ)×(closure Ω→ᵇℝ))
    (hB:DifferentiableAt ℝ B d.ξ)
    (hBbase:B d.ξ=(d.closedU,d.closedV))
    (Zm:(Fin N→E)→Fin N→ℝ×ℝ)
    (RU RV:(Fin N→E)→Fin N→E→ℝ)
    (hv:∀ᶠβ in 𝓝 d.ξ,∀x:closure Ω,
      (B β).1 x=∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq β (Zm β) (RU β) j x ∧
      (B β).2 x=∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq β (Zm β) (RV β) j x)
    (i:Fin N) (k:Fin 2) :
    ∃D:BackgroundParameterData d i k,
      D.Z=Zm ∧ D.RU=RU ∧ D.RV=RV ∧
      D.BU=(fun t=>(B (d.ξ+t • configurationCoordinateDirection i k)).1) ∧
      D.BV=(fun t=>(B (d.ξ+t • configurationCoordinateDirection i k)).2) ∧
      D.DBU=(fderiv ℝ B d.ξ (configurationCoordinateDirection i k)).1 ∧
      D.DBV=(fderiv ℝ B d.ξ (configurationCoordinateDirection i k)).2 := by
  let v:=configurationCoordinateDirection i k
  have hp:HasDerivAt (fun t:ℝ=>d.ξ+t • v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add d.ξ
  have hd:=hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have hnear:=hp.continuousAt.eventually (by simpa only [zero_smul,add_zero] using hv)
  have hb0:=hv.self_of_nhds
  let D:BackgroundParameterData d i k:={
    Z:=Zm, RU:=RU, RV:=RV
    BU:=fun t=>(B (d.ξ+t • v)).1
    BV:=fun t=>(B (d.ξ+t • v)).2
    DBU:=(fderiv ℝ B d.ξ v).1
    DBV:=(fderiv ℝ B d.ξ v).2
    hBU:=hd.fst
    hBV:=hd.snd
    hUbase:=by
      intro x hx
      have hh:=(hb0 ⟨x,subset_closure hx⟩).1
      rw [hBbase] at hh
      exact hh.symm
    hVbase:=by
      intro x hx
      have hh:=(hb0 ⟨x,subset_closure hx⟩).2
      rw [hBbase] at hh
      exact hh.symm
    hvalues:=hnear }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end PlanarArxiv.Construction

