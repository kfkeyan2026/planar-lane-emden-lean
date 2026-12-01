import ProjectionGraphFlattening
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.ProjectionBoundaryGeometry

def graphCutoffExtension (c : ℝ) (b : ContDiffBump c)
    (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x * ψ x

theorem graphCutoffExtension_contDiff {c : ℝ} (b : ContDiffBump c)
    {ψ : ℝ → ℝ} {I : Set ℝ} {n : ℕ∞} (hI : IsOpen I)
    (hψ : ContDiffOn ℝ n ψ I) (hb : Metric.closedBall c b.rOut ⊆ I) :
    ContDiff ℝ n (graphCutoffExtension c b ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport b
  · have hxI : x ∈ I := hb (by simpa [b.tsupport_eq] using hx)
    have hψx : ContDiffAt ℝ n ψ x :=
      (hψ x hxI).contDiffAt (hI.mem_nhds hxI)
    convert! b.contDiffAt.mul hψx using 1
  · have hbzero : b =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have heq : graphCutoffExtension c b ψ =ᶠ[𝓝 x]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hbzero] with y hy
      change b y = (0 : ℝ) at hy
      simp [graphCutoffExtension, hy]
    have hzero : ContDiffAt ℝ n (fun _ : ℝ => (0 : ℝ)) x :=
      contDiffAt_const
    exact hzero.congr_of_eventuallyEq heq

theorem graphCutoffExtension_hasCompactSupport {c : ℝ} (b : ContDiffBump c)
    (ψ : ℝ → ℝ) : HasCompactSupport (graphCutoffExtension c b ψ) := by
  have hs : Function.support (graphCutoffExtension c b ψ) ⊆
      Function.support (fun x : ℝ => b x) := by
    intro x hx
    change graphCutoffExtension c b ψ x ≠ 0 at hx
    change b x ≠ 0
    intro hbx
    exact hx (by simp [graphCutoffExtension, hbx])
  have ht : tsupport (graphCutoffExtension c b ψ) ⊆
      tsupport (fun x : ℝ => b x) :=
    closure_mono hs
  have hc : IsCompact (tsupport (fun x : ℝ => b x)) :=
    b.hasCompactSupport
  exact hc.of_isClosed_subset
    (isClosed_tsupport (graphCutoffExtension c b ψ)) ht

theorem graphCutoffExtension_eventuallyEq {c x : ℝ} (b : ContDiffBump c)
    (ψ : ℝ → ℝ) (hx : x ∈ Metric.ball c b.rIn) :
    graphCutoffExtension c b ψ =ᶠ[𝓝 x] ψ := by
  filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
  change b y = (1 : ℝ) at hy
  simp [graphCutoffExtension, hy]

theorem graphCutoffExtension_deriv_eq {c x : ℝ} (b : ContDiffBump c)
    (ψ : ℝ → ℝ) (hx : x ∈ Metric.ball c b.rIn) :
    deriv (graphCutoffExtension c b ψ) x = deriv ψ x := by
  exact (graphCutoffExtension_eventuallyEq b ψ hx).deriv_eq

end RadialPower.ProjectionBoundaryGeometry

#print axioms RadialPower.ProjectionBoundaryGeometry.graphCutoffExtension_contDiff
#print axioms RadialPower.ProjectionBoundaryGeometry.graphCutoffExtension_hasCompactSupport
#print axioms RadialPower.ProjectionBoundaryGeometry.graphCutoffExtension_eventuallyEq
#print axioms RadialPower.ProjectionBoundaryGeometry.graphCutoffExtension_deriv_eq
