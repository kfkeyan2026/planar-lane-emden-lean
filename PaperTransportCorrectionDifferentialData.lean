import TransportCorrectionDifferentialData
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperTransportCorrectionDataOperators
import TransportCorrectionRetainedMoments
import PaperTransportCorrectionForcingContinuity
import TransportCorrectionRadialCutoffData
import PaperSharpEquationBridge

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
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

/-- Actual ordinary derivatives and the same local family. This record contains
no transported equation, forcing estimate, or differentiated moment conclusion. -/
structure ActualTransportDifferentialData {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) {η C : ℝ} (a : ActualNonlinearCorrection d χ η C) (i : Fin N) (k : Fin 2) where
  w : ℝ → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)
  dw : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)
  Q : ℝ → Fin N×Fin 2 → closure Ω →ᵇ ℝ
  DQ : Fin N×Fin 2 → closure Ω →ᵇ ℝ
  c : ℝ → Fin N×Fin 2 → ℝ
  dc : Fin N×Fin 2 → ℝ
  SU : ℝ → closure Ω →ᵇ ℝ
  SV : ℝ → closure Ω →ᵇ ℝ
  BU : ℝ → closure Ω →ᵇ ℝ
  BV : ℝ → closure Ω →ᵇ ℝ
  DSU : closure Ω →ᵇ ℝ
  DSV : closure Ω →ᵇ ℝ
  DBU : closure Ω →ᵇ ℝ
  DBV : closure Ω →ᵇ ℝ
  Z : (Fin N → E) → Fin N → ℝ×ℝ
  RU : (Fin N → E) → Fin N → E → ℝ
  RV : (Fin N → E) → Fin N → E → ℝ
  hw : HasDerivAt w dw 0
  hQ : ∀j,HasDerivAt (fun t => Q t j) (DQ j) 0
  hc : HasDerivAt c dc 0
  hc₀ : c 0=a.c
  hSU : HasDerivAt SU DSU 0
  hSV : HasDerivAt SV DSV 0
  hBU : HasDerivAt BU DBU 0
  hBV : HasDerivAt BV DBV 0
  hφ : a.φ=closedDatumExtension (w 0).1
  hψ : a.ψ=closedDatumExtension (w 0).2
  hZ : Z d.ξ=d.z
  hUbase : EqOn (fun x => ∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ (Z d.ξ) (RU d.ξ) j x) d.sumU Ω
  hVbase : EqOn (fun x => ∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ (Z d.ξ) (RV d.ξ) j x) d.sumV Ω
  hspec : ∀ᶠt in 𝓝 (0:ℝ),let β:=d.ξ+t • configurationCoordinateDirection i k;
    ActualProjectionSpec hΩ hb hgraph d.p d.κ d.hp d.hq β (Z β) (RU β) (RV β)
  hvalues : ∀ᶠt in 𝓝 (0:ℝ),let β:=d.ξ+t • configurationCoordinateDirection i k;
    ∀x:closure Ω,
    SU t x=(∑j,(max (matchedCellV d.p d.κ d.hp d.hq β (Z β) j x) 0)^d.p) ∧
    SV t x=(∑j,(max (matchedCellU d.p d.κ d.hp d.hq β (Z β) j x) 0)^(d.κ*d.p)) ∧
    BU t x=(∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq β (Z β) (RU β) j x) ∧
    BV t x=(∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq β (Z β) (RV β) j x)
  hQliteral : ∀ᶠt in 𝓝 (0:ℝ),∀j : Fin N×Fin 2,EqOn
    (translationTestingWeight χ
      (Real.exp (-physicalMatchingL d.p d.κ Z j.1 (d.ξ+t • configurationCoordinateDirection i k)))
      ((d.ξ+t • configurationCoordinateDirection i k) j.1) j.2)
    (closedDatumExtension (Q t j)) Ω
  hzero : ∀ᶠt in 𝓝 (0:ℝ),bcfFiniteMoment (closedIntegralCLM hΩ hb) (Q t) (w t)=0
  hordinaryU : IsH01Poisson Ω (fun x => d.sharpPotentialU (w 0) x*
    (closedDatumExtension dw.2 x+closedDatumExtension DBV x)+
    ∑j,dc j*d.testingWeight χ j x+∑j,a.c j*closedDatumExtension (DQ j) x-
    closedDatumExtension DSU x) (closedDatumExtension dw.1)
  hordinaryV : IsH01Poisson Ω (fun x => d.sharpPotentialV (w 0) x*
    (closedDatumExtension dw.1 x+closedDatumExtension DBU x)+
    ∑j,dc j*d.testingWeight χ j x+∑j,a.c j*closedDatumExtension (DQ j) x-
    closedDatumExtension DSV x) (closedDatumExtension dw.2)

namespace ActualTransportDifferentialData
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
  {χ : ℝ → ℝ} {η C : ℝ} {a : ActualNonlinearCorrection d χ η C} {i : Fin N} {k : Fin 2}

def residualDerivativeU (D : ActualTransportDifferentialData d χ a i k) : closure Ω →ᵇ ℝ :=
  letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  D.DSU-bcfPowerCoefficient d.p d.hp (D.BV 0)*D.DBV

def residualDerivativeV (D : ActualTransportDifferentialData d χ a i k) : closure Ω →ᵇ ℝ :=
  letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  D.DSV-bcfPowerCoefficient (d.κ*d.p) d.hq (D.BU 0)*D.DBU

def transportedU (D : ActualTransportDifferentialData d χ a i k) (ζ : ℝ → ℝ) : E → ℝ :=
  fun x => closedDatumExtension D.dw.1 x+ζ ‖x-d.ξ i‖*classicalPartial a.φ k x

def transportedV (D : ActualTransportDifferentialData d χ a i k) (ζ : ℝ → ℝ) : E → ℝ :=
  fun x => closedDatumExtension D.dw.2 x+ζ ‖x-d.ξ i‖*classicalPartial a.ψ k x

def forcingU (D : ActualTransportDifferentialData d χ a i k) (ζ : ℝ → ℝ) : E → ℝ :=
  fun x => (d.sharpPotentialU (D.w 0) x-d.potentialU x)*
    (closedDatumExtension D.DBV x+ζ ‖x-d.ξ i‖*classicalPartial d.sumV k x)-
    (closedDatumExtension D.residualDerivativeU x+ζ ‖x-d.ξ i‖*classicalPartial d.residualU k x)-
    transportCommutator (fun y => ζ ‖y-d.ξ i‖) a.φ k x+
    ∑j,a.c j*(closedDatumExtension (D.DQ j) x+ζ ‖x-d.ξ i‖*classicalPartial (d.testingWeight χ j) k x)

def forcingV (D : ActualTransportDifferentialData d χ a i k) (ζ : ℝ → ℝ) : E → ℝ :=
  fun x => (d.sharpPotentialV (D.w 0) x-d.potentialV x)*
    (closedDatumExtension D.DBU x+ζ ‖x-d.ξ i‖*classicalPartial d.sumU k x)-
    (closedDatumExtension D.residualDerivativeV x+ζ ‖x-d.ξ i‖*classicalPartial d.residualV k x)-
    transportCommutator (fun y => ζ ‖y-d.ξ i‖) a.ψ k x+
    ∑j,a.c j*(closedDatumExtension (D.DQ j) x+ζ ‖x-d.ξ i‖*classicalPartial (d.testingWeight χ j) k x)

def moments (D : ActualTransportDifferentialData d χ a i k) (ζ : ℝ → ℝ) : Fin N×Fin 2 → ℝ :=
  retainedTestingMoment χ ζ d.p d.κ D.Z d.ξ (configurationCoordinateDirection i k) (D.w 0)

end ActualTransportDifferentialData
end PlanarArxiv.Construction
