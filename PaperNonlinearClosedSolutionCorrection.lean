import PaperNonlinearClosedCorrectedPoisson
import PaperNonlinearActualCorrection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open Set
open scoped BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionWeak ProjectionCell Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A closed-space solution with its two proved smallness bounds gives the
literal nonlinear correction record, without selecting another solution. -/
def closedSolutionCorrection {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ} {η C:ℝ} (hχ:Continuous χ)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (c:Fin N×Fin 2→ℝ)
    (hs:let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c)
    (hz:‖z.1‖+‖z.2‖ ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η)
    (hc:(∑j,|c j|) ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η/d.p) :
    ActualNonlinearCorrection d χ η C := by
  have hh:=actual_closed_fixed_point_poisson hΩ hb hgraph d hχ z c hs
  have hU:=hh.1
  have hV:=hh.2.1
  have hUc:=hh.2.2.1
  have hVc:=hh.2.2.2.1
  have hU0:=hh.2.2.2.2.1
  have hV0:=hh.2.2.2.2.2
  have hPU:ContDiffOn ℝ 1 d.sumU (closure Ω):=
    ContDiffOn.sum (fun j _=>(d.hspec j).2.2.1.of_le (by norm_num))
  have hPV:ContDiffOn ℝ 1 d.sumV (closure Ω):=
    ContDiffOn.sum (fun j _=>(d.hspec j).2.2.2.1.of_le (by norm_num))
  refine {
    φ:=closedDatumExtension z.1
    ψ:=closedDatumExtension z.2
    c:=c
    hφ:=by simpa only [add_sub_cancel_left] using hUc.sub hPU
    hψ:=by simpa only [add_sub_cancel_left] using hVc.sub hPV
    hφzero:=?_
    hψzero:=?_
    horth:=hs.horth
    small:=by simpa only [closedDatum_starGauge_one hb] using hz
    multiplierSmall:=hc
    poissonU:=hU
    poissonV:=hV
    correctedU_C1:=hUc
    correctedV_C1:=hVc
    correctedU_zero:=hU0
    correctedV_zero:=hV0}
  · intro x hx
    have hP:d.sumU x=0:=Finset.sum_eq_zero (fun j _=>(d.hspec j).2.2.2.2.1 hx)
    have hh:=hU0 hx
    change d.sumU x+closedDatumExtension z.1 x=0 at hh
    simpa only [hP,zero_add] using hh
  · intro x hx
    have hP:d.sumV x=0:=Finset.sum_eq_zero (fun j _=>(d.hspec j).2.2.2.2.2 hx)
    have hh:=hV0 hx
    change d.sumV x+closedDatumExtension z.2 x=0 at hh
    simpa only [hP,zero_add] using hh

end PlanarArxiv.Construction
