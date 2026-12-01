import TransportCorrectionDataOperators
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import TransportCorrectionOperatorIdentities
import PaperTransportCorrectionEquationActualResidual
import PaperTransportCorrectionEquationActual
import PaperTransportOriginalDataClauses

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The exact four paths estimated in Lemma 4.2 are the ordinary BCF
derivative plus the localized classical spatial derivative. In particular
the residual paths are identified through their actual Laplacian equations. -/
theorem actual_bcf_background_residual_transport_identities {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (Z : (Fin N → E) → Fin N → ℝ×ℝ) (RU RV : (Fin N → E) → Fin N → E → ℝ)
    (hZ : Z d.ξ=d.z)
    (hUbase : EqOn (fun x => ∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RU d.ξ) j x) d.sumU Ω)
    (hVbase : EqOn (fun x => ∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RV d.ξ) j x) d.sumV Ω)
    (ζ : ℝ → ℝ) (i : Fin N) (k : Fin 2)
    (SU SV BU BV : ℝ → closure Ω →ᵇ ℝ) (DSU DSV DBU DBV : closure Ω →ᵇ ℝ)
    (hSU : HasDerivAt SU DSU 0) (hSV : HasDerivAt SV DSV 0)
    (hBU : HasDerivAt BU DBU 0) (hBV : HasDerivAt BV DBV 0)
    (hspec : ∀ᶠt in 𝓝 (0:ℝ),let η:=d.ξ+t • configurationCoordinateDirection i k;
      ActualProjectionSpec hΩ hb hgraph d.p d.κ d.hp d.hq η (Z η) (RU η) (RV η))
    (hvalues : ∀ᶠt in 𝓝 (0:ℝ),let η:=d.ξ+t • configurationCoordinateDirection i k;
      ∀x:closure Ω,
      SU t x=(∑j,(max (matchedCellV d.p d.κ d.hp d.hq η (Z η) j x) 0)^d.p) ∧
      SV t x=(∑j,(max (matchedCellU d.p d.κ d.hp d.hq η (Z η) j x) 0)^(d.κ*d.p)) ∧
      BU t x=(∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq η (Z η) (RU η) j x) ∧
      BV t x=(∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq η (Z η) (RV η) j x)) :
    letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    let DR := DSU-bcfPowerCoefficient d.p d.hp (BV 0)*DBV
    let DS := DSV-bcfPowerCoefficient (d.κ*d.p) d.hq (BU 0)*DBU
    ∀x∈Ω,
      deriv (TransportData.projectionU hΩ hb hgraph d.p d.κ d.hp d.hq Z RU ζ d.ξ
        (configurationCoordinateDirection i k) x) 0 =
        closedDatumExtension DBU x+ζ ‖x-d.ξ i‖*classicalPartial d.sumU k x ∧
      deriv (TransportData.projectionV hΩ hb hgraph d.p d.κ d.hp d.hq Z RV ζ d.ξ
        (configurationCoordinateDirection i k) x) 0 =
        closedDatumExtension DBV x+ζ ‖x-d.ξ i‖*classicalPartial d.sumV k x ∧
      deriv (TransportData.residualU hΩ hb hgraph d.p d.κ d.hp d.hq Z RU RV ζ d.ξ
        (configurationCoordinateDirection i k) x) 0 =
        closedDatumExtension DR x+ζ ‖x-d.ξ i‖*classicalPartial d.residualU k x ∧
      deriv (TransportData.residualV hΩ hb hgraph d.p d.κ d.hp d.hq Z RU RV ζ d.ξ
        (configurationCoordinateDirection i k) x) 0 =
        closedDatumExtension DS x+ζ ‖x-d.ξ i‖*classicalPartial d.residualV k x := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  intro DR DS
  let U := fun η x => ∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq η (Z η) (RU η) j x
  let V := fun η x => ∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq η (Z η) (RV η) j x
  let R := fun η x => projectedResidualU hΩ hb hgraph d.p d.κ d.hp d.hq η (Z η) (RU η) (RV η) x
  let S := fun η x => projectedResidualV hΩ hb hgraph d.p d.κ d.hp d.hq η (Z η) (RU η) (RV η) x
  have hspec₀ : ActualProjectionSpec hΩ hb hgraph d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RU d.ξ) (RV d.ξ) := by
    simpa only [zero_smul,add_zero] using hspec.self_of_nhds
  have hR₀ : EqOn (R d.ξ) d.residualU Ω := by
    have hi := projected_residual_source_identity hΩ hb hgraph d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RU d.ξ) (RV d.ξ) (fun j => ⟨(hspec₀ j).1,(hspec₀ j).2.1,
        (hspec₀ j).2.2.1,(hspec₀ j).2.2.2.1⟩)
    intro x hx
    have hh := (hi x hx).1
    have hVx := hVbase hx
    dsimp only at hVx
    change R d.ξ x = (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)-
      (d.sumV x)^d.p
    exact hh.trans (by rw [hVx,hZ])
  have hS₀ : EqOn (S d.ξ) d.residualV Ω := by
    have hi := projected_residual_source_identity hΩ hb hgraph d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RU d.ξ) (RV d.ξ) (fun j => ⟨(hspec₀ j).1,(hspec₀ j).2.1,
        (hspec₀ j).2.2.1,(hspec₀ j).2.2.2.1⟩)
    intro x hx
    have hh := (hi x hx).2.1
    have hUx := hUbase hx
    dsimp only at hUx
    change S d.ξ x = (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))-
      (d.sumU x)^(d.κ*d.p)
    exact hh.trans (by rw [hUx,hZ])
  obtain ⟨hu,hv,hr,hs⟩ := actual_background_residual_C1 d
  have hU : ∀ᶠt in 𝓝 (0:ℝ),EqOn (U (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (BU t)) Ω := by
    filter_upwards [hvalues] with t ht
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (ht ⟨x,subset_closure hx⟩).2.2.1.symm
  have hV : ∀ᶠt in 𝓝 (0:ℝ),EqOn (V (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (BV t)) Ω := by
    filter_upwards [hvalues] with t ht
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (ht ⟨x,subset_closure hx⟩).2.2.2.symm
  have hres := (hspec.and hvalues).mono (fun t ht =>
    actual_raw_bcf_residual_identity hΩ hb hgraph d.p d.κ d.hp d.hq
      (d.ξ+t • configurationCoordinateDirection i k)
      (Z (d.ξ+t • configurationCoordinateDirection i k))
      (RU (d.ξ+t • configurationCoordinateDirection i k))
      (RV (d.ξ+t • configurationCoordinateDirection i k)) ht.1
      (SU t) (SV t) (BU t) (BV t) ht.2)
  have hR : ∀ᶠt in 𝓝 (0:ℝ),EqOn (R (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (SU t-bcfPositivePower d.p d.hp (BV t))) Ω := by
    filter_upwards [hres] with t ht
    intro x hx
    simpa only [R,closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.sub_apply,bcfPositivePower,bcfComposition_apply] using (ht x hx).1
  have hS : ∀ᶠt in 𝓝 (0:ℝ),EqOn (S (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (SV t-bcfPositivePower (d.κ*d.p) d.hq (BU t))) Ω := by
    filter_upwards [hres] with t ht
    intro x hx
    simpa only [S,closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.sub_apply,bcfPositivePower,bcfComposition_apply] using (ht x hx).2
  intro x hx
  have hDU := bcf_coordinate_transport_hasDerivAt hΩ BU DBU hBU U d.ξ ζ i k hU (hu.congr hUbase) hx
  have hDV := bcf_coordinate_transport_hasDerivAt hΩ BV DBV hBV V d.ξ ζ i k hV (hv.congr hVbase) hx
  have hDR := bcf_coordinate_transport_hasDerivAt hΩ _ DR
    (bcf_raw_residual_hasDerivAt d.hp SU BV DSU DBV hSU hBV) R d.ξ ζ i k hR
    (hr.congr hR₀) hx
  have hDS := bcf_coordinate_transport_hasDerivAt hΩ _ DS
    (bcf_raw_residual_hasDerivAt d.hq SV BU DSV DBU hSV hBU) S d.ξ ζ i k hS
    (hs.congr hS₀) hx
  have heR : fderiv ℝ (R d.ξ) x=fderiv ℝ d.residualU x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => hR₀ hy))
  have heS : fderiv ℝ (S d.ξ) x=fderiv ℝ d.residualV x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => hS₀ hy))
  have heU : fderiv ℝ (U d.ξ) x=fderiv ℝ d.sumU x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => hUbase hy))
  have heV : fderiv ℝ (V d.ξ) x=fderiv ℝ d.sumV x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => hVbase hy))
  refine ⟨?_,?_,?_,?_⟩
  · have hh := hDU.deriv
    simp only [classicalPartial,heU] at hh
    exact hh
  · have hh := hDV.deriv
    simp only [classicalPartial,heV] at hh
    exact hh
  · have hh := hDR.deriv
    simp only [classicalPartial,heR] at hh
    exact hh
  · have hh := hDS.deriv
    simp only [classicalPartial,heS] at hh
    exact hh

end PlanarArxiv.Construction
