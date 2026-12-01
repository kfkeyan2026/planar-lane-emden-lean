import TransportCorrectionSharpSolution
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperTransportCorrectionDifferentialData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_coordinate_transport_sharp_solution {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ ζ : ℝ → ℝ} {η C : ℝ} {a : ActualNonlinearCorrection d χ η C} {i : Fin N} {k : Fin 2}
    (D : ActualTransportDifferentialData d χ a i k)
    (hρ : 0 < ρ) (hinside : ∀j,ball (d.ξ j) (4*ρ)⊆Ω)
    (hsep : ∀i j,i≠j → Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1)
    (hχcut : ∀r,2*ρ ≤ r → χ r=0)
    (hζ : ContDiff ℝ ∞ ζ) (hone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hcut : ∀r,7*ρ/2 ≤ r → ζ r=0) :
    Continuous (D.transportedU ζ) ∧ Continuous (D.transportedV ζ) ∧
    ContinuousOn (D.forcingU ζ) (closure Ω) ∧ ContinuousOn (D.forcingV ζ) (closure Ω) ∧
    d.SharpSolution (D.w 0) χ (D.forcingU ζ) (D.forcingV ζ)
      (D.transportedU ζ) (D.transportedV ζ) D.dc (D.moments ζ) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨hz,hzc,hzs⟩ := radial_transport_cutoff_data hρ (d.ξ i) (hinside i) hζ hone hcut
  have hU : Continuous (D.transportedU ζ) := (closedDatumExtension D.dw.1).continuous.add
    (compact_cutoff_partial_continuous hΩ (a.hφ.mono subset_closure) hz.continuous hzs k)
  have hV : Continuous (D.transportedV ζ) := (closedDatumExtension D.dw.2).continuous.add
    (compact_cutoff_partial_continuous hΩ (a.hψ.mono subset_closure) hz.continuous hzs k)
  have hbaseU (x : E) (hx : x∈Ω) : D.BU 0 ⟨x,subset_closure hx⟩=d.sumU x := by
    have hh := (D.hvalues.self_of_nhds ⟨x,subset_closure hx⟩).2.2.1
    simp only [zero_smul,add_zero] at hh
    exact hh.trans (D.hUbase hx)
  have hbaseV (x : E) (hx : x∈Ω) : D.BV 0 ⟨x,subset_closure hx⟩=d.sumV x := by
    have hh := (D.hvalues.self_of_nhds ⟨x,subset_closure hx⟩).2.2.2
    simp only [zero_smul,add_zero] at hh
    exact hh.trans (D.hVbase hx)
  have hn := actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  have hrawU (x : E) (hx : x∈Ω) : closedDatumExtension D.DSU x =
      closedDatumExtension D.residualDerivativeU x+d.potentialU x*closedDatumExtension D.DBV x := by
    have hvpos : 0 ≤ d.sumV x := (hn x (subset_closure hx)).2.1
    have hpot : d.potentialU x=d.p*(d.sumV x)^(d.p-1) := rfl
    simp only [ActualTransportDifferentialData.residualDerivativeU,
      closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.mul_apply,bcfPowerCoefficient_apply,hbaseV x hx,
      max_eq_left hvpos,hpot]
    ring
  have hrawV (x : E) (hx : x∈Ω) : closedDatumExtension D.DSV x =
      closedDatumExtension D.residualDerivativeV x+d.potentialV x*closedDatumExtension D.DBU x := by
    have hup : 0 ≤ d.sumU x := (hn x (subset_closure hx)).1
    have hpot : d.potentialV x=(d.κ*d.p)*(d.sumU x)^(d.κ*d.p-1) := rfl
    simp only [ActualTransportDifferentialData.residualDerivativeV,
      closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.mul_apply,bcfPowerCoefficient_apply,hbaseU x hx,
      max_eq_left hup,hpot]
    ring
  have hordinaryU : IsH01Poisson Ω (fun x =>
      (d.p*(max (d.sumV x+a.ψ x) 0)^(d.p-1))*(closedDatumExtension D.dw.2 x+closedDatumExtension D.DBV x)+
      ∑j,D.dc j*d.testingWeight χ j x+∑j,a.c j*closedDatumExtension (D.DQ j) x-
      closedDatumExtension D.DSU x) (closedDatumExtension D.dw.1) := by
    simpa only [ActualLinearBackground.sharpPotentialU,D.hψ] using D.hordinaryU
  have hordinaryV : IsH01Poisson Ω (fun x =>
      ((d.κ*d.p)*(max (d.sumU x+a.φ x) 0)^(d.κ*d.p-1))*(closedDatumExtension D.dw.1 x+closedDatumExtension D.DBU x)+
      ∑j,D.dc j*d.testingWeight χ j x+∑j,a.c j*closedDatumExtension (D.DQ j) x-
      closedDatumExtension D.DSV x) (closedDatumExtension D.dw.2) := by
    simpa only [ActualLinearBackground.sharpPotentialV,D.hφ] using D.hordinaryV
  have hpde := actual_nonlinear_transport_equation hχ hnear a
    (fun x => ζ ‖x-d.ξ i‖) (closedDatumExtension D.dw.1) (closedDatumExtension D.dw.2)
    (closedDatumExtension D.DBU) (closedDatumExtension D.DBV)
    (closedDatumExtension D.DSU) (closedDatumExtension D.DSV)
    (closedDatumExtension D.residualDerivativeU) (closedDatumExtension D.residualDerivativeV)
    (fun j => closedDatumExtension (D.DQ j)) D.dc hz hzc hzs hordinaryU hordinaryV hrawU hrawV k
  have hforcing := actual_transport_forcing_continuousOn hχ hnear a
    (fun x => ζ ‖x-d.ξ i‖) (closedDatumExtension D.DBU) (closedDatumExtension D.DBV)
    (closedDatumExtension D.residualDerivativeU) (closedDatumExtension D.residualDerivativeV)
    (fun j => closedDatumExtension (D.DQ j))
    (closedDatumExtension D.DBU).continuous.continuousOn (closedDatumExtension D.DBV).continuous.continuousOn
    (closedDatumExtension D.residualDerivativeU).continuous.continuousOn
    (closedDatumExtension D.residualDerivativeV).continuous.continuousOn
    (fun j => (closedDatumExtension (D.DQ j)).continuous.continuousOn) hz hzc hzs k
  have hforcing' : ContinuousOn (D.forcingU ζ) (closure Ω) ∧ ContinuousOn (D.forcingV ζ) (closure Ω) := by
    unfold ActualTransportDifferentialData.forcingU ActualTransportDifferentialData.forcingV
    simpa only [ActualLinearBackground.sharpPotentialU,ActualLinearBackground.sharpPotentialV,D.hφ,D.hψ] using hforcing
  have hwu : ContDiffOn ℝ 1 (closedDatumExtension (D.w 0).1) Ω :=
    D.hφ ▸ a.hφ.mono subset_closure
  have hwv : ContDiffOn ℝ 1 (closedDatumExtension (D.w 0).2) Ω :=
    D.hψ ▸ a.hψ.mono subset_closure
  have hmoment := actual_bcf_retained_transport_moments hΩ hb hρ d.ξ hinside hsep
    hχ hnear hχcut (hζ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))) hone hcut
    d.p d.κ D.Z i k D.Q D.w D.DQ D.dw D.hQ D.hw D.hzero D.hQliteral hwu hwv
  refine ⟨hU,hV,hforcing'.1,hforcing'.2,hU.continuousOn,hV.continuousOn,?_,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ hpde.1
    intro x _
    simp only [ActualTransportDifferentialData.forcingU,ActualTransportDifferentialData.transportedV,
      ActualLinearBackground.sharpPotentialU,D.hψ]
    ring
  · apply isH01Poisson_source_congr hΩ hpde.2
    intro x _
    simp only [ActualTransportDifferentialData.forcingV,ActualTransportDifferentialData.transportedU,
      ActualLinearBackground.sharpPotentialV,D.hφ]
    ring
  · intro j
    simpa only [ActualLinearBackground.testingWeight,physicalMatchingL,D.hZ,
      ActualTransportDifferentialData.transportedU,ActualTransportDifferentialData.transportedV,
      D.hφ,D.hψ,ActualTransportDifferentialData.moments] using hmoment j

end PlanarArxiv.Construction
