import TransportCorrectionForcingIdentification
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperTransportCorrectionSharpSolution
import PaperTransportCorrectionForcingFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
  {χ : ℝ → ℝ} {η C : ℝ} {a : ActualNonlinearCorrection d χ η C} {i : Fin N} {k : Fin 2}

theorem differential_data_base_solution (D : ActualTransportDifferentialData d χ a i k) :
    let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU (D.w 0)
    d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
      (closedDatumExtension (D.w 0).1) (closedDatumExtension (D.w 0).2) a.c := by
  intro F
  have hsource := actual_nonlinear_correction_source_poisson a
  have hf := actual_closed_nonlinear_forcing_identity d (D.w 0)
  have hn := actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  refine ⟨D.hφ ▸ a.hφ.continuousOn,D.hψ ▸ a.hψ.continuousOn,?_,?_,?_⟩
  · rw [← D.hφ]
    apply isH01Poisson_source_congr hΩ hsource.1
    intro x hx
    have hp : d.potentialU x=d.p*(d.sumV x)^(d.p-1) := rfl
    have hv : 0 ≤ d.sumV x := (hn x (subset_closure hx)).2.1
    dsimp only [F]
    rw [hf.1 x hx,← d.residual_eq_original.1 hx]
    simp only [physicalNonlinearRemainder,hp,D.hψ,max_eq_left hv]
    ring
  · rw [← D.hψ]
    apply isH01Poisson_source_congr hΩ hsource.2
    intro x hx
    have hp : d.potentialV x=(d.κ*d.p)*(d.sumU x)^(d.κ*d.p-1) := rfl
    have hu : 0 ≤ d.sumU x := (hn x (subset_closure hx)).1
    dsimp only [F]
    rw [hf.2 x hx,← d.residual_eq_original.2 hx]
    simp only [physicalNonlinearRemainder,hp,D.hφ,max_eq_left hu]
    ring
  · simpa only [D.hφ,D.hψ] using a.horth

theorem differential_data_forcing_identity (D : ActualTransportDifferentialData d χ a i k)
    (ζ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) :
    let v := configurationCoordinateDirection i k
    let dU := fun x => deriv (TransportData.projectionU hΩ hb hgraph d.p d.κ d.hp d.hq D.Z D.RU ζ d.ξ v x) 0
    let dV := fun x => deriv (TransportData.projectionV hΩ hb hgraph d.p d.κ d.hp d.hq D.Z D.RV ζ d.ξ v x) 0
    let dR := fun x => deriv (TransportData.residualU hΩ hb hgraph d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ v x) 0
    let dS := fun x => deriv (TransportData.residualV hΩ hb hgraph d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ v x) 0
    let dQ := actualTestingTransportDerivative χ ζ d.p d.κ D.Z d.ξ v
    EqOn (D.forcingU ζ) (fun x => (d.sharpPotentialU (D.w 0) x-d.potentialU x)*dV x-dR x-
      transportCommutator (fun y => ζ ‖y-d.ξ i‖) (closedDatumExtension (D.w 0).1) k x+∑j,a.c j*dQ j x) Ω ∧
    EqOn (D.forcingV ζ) (fun x => (d.sharpPotentialV (D.w 0) x-d.potentialV x)*dU x-dS x-
      transportCommutator (fun y => ζ ‖y-d.ξ i‖) (closedDatumExtension (D.w 0).2) k x+∑j,a.c j*dQ j x) Ω := by
  intro v dU dV dR dS dQ
  have hid := actual_bcf_background_residual_transport_identities d D.Z D.RU D.RV
    D.hZ D.hUbase D.hVbase ζ i k D.SU D.SV D.BU D.BV D.DSU D.DSV D.DBU D.DBV
    D.hSU D.hSV D.hBU D.hBV D.hspec D.hvalues
  have hq (j : Fin N×Fin 2) (x : E) (hx : x∈Ω) : dQ j x =
      closedDatumExtension (D.DQ j) x+ζ ‖x-d.ξ i‖*classicalPartial (d.testingWeight χ j) k x := by
    have hh := bcf_coordinate_transport_hasDerivAt hΩ (fun t => D.Q t j) (D.DQ j) (D.hQ j)
      (fun β => translationTestingWeight χ (Real.exp (-physicalMatchingL d.p d.κ D.Z j.1 β)) (β j.1) j.2)
      d.ξ ζ i k (D.hQliteral.mono (fun _ ht => ht j))
      (translationTestingWeight_contDiff hχ hnear _ _ _).contDiffOn hx
    dsimp only [dQ,actualTestingTransportDerivative,v]
    simpa only [physicalMatchingL,D.hZ,ActualLinearBackground.testingWeight] using hh.deriv
  constructor
  · intro x hx
    have hh := hid x hx
    have hr := hh.2.2.1
    change dR x=closedDatumExtension D.residualDerivativeU x+ζ ‖x-d.ξ i‖*classicalPartial d.residualU k x at hr
    dsimp only [ActualTransportDifferentialData.forcingU]
    rw [← hh.2.1,← hr,D.hφ]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [hq j x hx])
  · intro x hx
    have hh := hid x hx
    have hr := hh.2.2.2
    change dS x=closedDatumExtension D.residualDerivativeV x+ζ ‖x-d.ξ i‖*classicalPartial d.residualV k x at hr
    dsimp only [ActualTransportDifferentialData.forcingV]
    rw [← hh.1,← hr,D.hψ]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [hq j x hx])

end PlanarArxiv.Construction
