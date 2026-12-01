import NonlinearLocalLaplacianJets
import LinearPhysicalTailDecomposition
import PlaneLogBarrier
import ResidualProjectionPositiveActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
open ProjectionWeak ProjectionCell ProjectionTail ProjectionSpatial ProjectedLinear LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem laplacian_eq_of_eventuallyEq {f g:E→ℝ} {x:E} (he:f=ᶠ[𝓝 x]g) :
    Laplacian.laplacian f x=Laplacian.laplacian g x := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]

theorem physical_cell_laplacian_remainder (w:ℝ→ℝ) (A q b c L:ℝ) (ξ x:E) (hx:x≠ξ)
    (hr:ContDiffAt ℝ 2
      (fun y:E=>(A/q)*logTailRemainder w b c (‖y-ξ‖/Real.exp (-L))) x) :
    Laplacian.laplacian (physicalRadialComponent A q (Real.exp (-L)) ξ w) x=
      Laplacian.laplacian (fun y:E=>(A/q)*logTailRemainder w b c (‖y-ξ‖/Real.exp (-L))) x := by
  have he := physical_cell_log_decomposition_nhds w A q b c L ξ x hx
  have hlog := PlaneLiouville.log_norm_C2 hx
  have hc : ContDiffAt ℝ 2 (fun y:E=>(A/q)*(q+c-b*L)-((A/q)*b)*Real.log ‖y-ξ‖) x :=
    contDiffAt_const.sub (contDiffAt_const.mul hlog)
  have hs : Laplacian.laplacian (fun y:E=>((A/q)*b)*Real.log ‖y-ξ‖) x=
      ((A/q)*b)*Laplacian.laplacian (fun y:E=>Real.log ‖y-ξ‖) x :=
    laplacian_smul ((A/q)*b) hlog
  have hzero : Laplacian.laplacian (fun y:E=>(A/q)*(q+c-b*L)-((A/q)*b)*Real.log ‖y-ξ‖) x=0 := by
    change Laplacian.laplacian ((fun _:E=>(A/q)*(q+c-b*L))-
      (fun y:E=>((A/q)*b)*Real.log ‖y-ξ‖)) x=0
    rw [(contDiffAt_const (c:=(A/q)*(q+c-b*L))).laplacian_sub (contDiffAt_const.mul hlog),
      laplacian_const,Pi.zero_apply,hs,PlaneLiouville.laplacian_log_norm hx]
    ring
  rw [laplacian_eq_of_eventuallyEq he]
  change Laplacian.laplacian ((fun y:E=>(A/q)*(q+c-b*L)-((A/q)*b)*Real.log ‖y-ξ‖)+
    (fun y:E=>(A/q)*logTailRemainder w b c (‖y-ξ‖/Real.exp (-L)))) x=_
  rw [hc.laplacian_add hr,hzero,zero_add]

/-- On every genuine noncentral neighborhood the physical nonlinear sources
are exactly the negative Laplacians of the actual logarithmic remainders. -/
theorem actual_physical_sources_remainder_germs {p q s:ℝ} (a:PowerSolution p q s)
    (hp:1<p) (hq:1<q) (L:ℝ) (ξ x:E) (hx:x≠ξ)
    (hU:ContDiffAt ℝ 4 (fun y:E=>(amplitudeU p q L/q)*
      logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/Real.exp (-L))) x)
    (hV:ContDiffAt ℝ 4 (fun y:E=>(amplitudeV p q L/p)*
      logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/Real.exp (-L))) x) :
    (fun y:E=>(max (physicalRadialComponent (amplitudeV p q L) p (Real.exp (-L)) ξ a.v y) 0)^p)=ᶠ[𝓝 x]
      (fun y:E=>-Laplacian.laplacian (fun z:E=>(amplitudeU p q L/q)*
        logTailRemainder a.u (massA a) (tailC a) (‖z-ξ‖/Real.exp (-L))) y) ∧
    (fun y:E=>(max (physicalRadialComponent (amplitudeU p q L) q (Real.exp (-L)) ξ a.u y) 0)^q)=ᶠ[𝓝 x]
      (fun y:E=>-Laplacian.laplacian (fun z:E=>(amplitudeV p q L/p)*
        logTailRemainder a.v (massB a) (tailD a) (‖z-ξ‖/Real.exp (-L))) y) := by
  have hpde := (actual_defined_physical_cells a hp hq L ξ).2.2
  constructor
  · filter_upwards [eventually_ne_nhds hx,hU.eventually (by norm_num)] with y hy hcy
    exact (hpde y).1.symm.trans (congrArg Neg.neg (physical_cell_laplacian_remainder a.u _ _ _ _ L ξ y hy
      (hcy.of_le (by norm_num))))
  · filter_upwards [eventually_ne_nhds hx,hV.eventually (by norm_num)] with y hy hcy
    exact (hpde y).2.symm.trans (congrArg Neg.neg (physical_cell_laplacian_remainder a.v _ _ _ _ L ξ y hy
      (hcy.of_le (by norm_num))))

end RadialPower.NonlinearFixedPoint
