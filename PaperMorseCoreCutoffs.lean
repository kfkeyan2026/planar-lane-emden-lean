import PaperMorseCutoffIdentity
import GeometricConfigurationRadius
import Mathlib.Analysis.Calculus.BumpFunction.Basic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric DeGiorgi
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => PlanarPDE.Plane

theorem smoothGrad_tsupport_subset (f:E→ℝ):tsupport (smoothGradField f)⊆tsupport f:=by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hxf
  apply hx
  ext i
  simp [smoothGradField,fderiv_of_notMem_tsupport ℝ hxf]

/-- Actual smooth disjoint core cutoffs, equal to one at their own center,
zero at the other centers, with all gradient supports avoiding the centers. -/
theorem exists_disjoint_core_cutoffs {N:ℕ} {Ω:Set E} (a:Fin N→E)
    {ρ:ℝ} (hρ:0<ρ)
    (hinside:∀i,ball (a i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (a i) (4*ρ)) (ball (a j) (4*ρ))):
    ∃η:Fin N→E→ᵇℝ,
      (∀i,ContDiff ℝ ∞ (η i)) ∧(∀i,HasCompactSupport (η i)) ∧
      (∀i,tsupport (η i)⊆Ω) ∧
      (∀i j,i≠j→Disjoint (tsupport (η i)) (tsupport (η j))) ∧
      (∀i j,η i (a j)=if i=j then 1 else 0) ∧
      (∀i j,a j∉tsupport (smoothGradField (η i))):=by
  classical
  let β:∀i,ContDiffBump (a i):=fun i=>⟨ρ,2*ρ,hρ,by linarith⟩
  let η:Fin N→E→ᵇℝ:=fun i=>BoundedContinuousFunction.ofNormedAddCommGroup
    (β i) ((β i).contDiff (n:=⊤)).continuous 1 (fun x=>by
      rw[Real.norm_eq_abs,abs_of_nonneg ((β i).nonneg (x:=x))]
      exact (β i).le_one)
  have hs(i:Fin N):tsupport (η i)⊆ball (a i) (4*ρ):=by
    change tsupport (β i)⊆_
    rw[(β i).tsupport_eq]
    exact closedBall_subset_ball (by change 2*ρ<4*ρ;linarith)
  have hval(i j:Fin N):η i (a j)=if i=j then 1 else 0:=by
    by_cases hij:i=j
    · subst j
      simp only[ite_true]
      exact (β i).one_of_mem_closedBall (mem_closedBall_self hρ.le)
    · rw[if_neg hij]
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      exact Set.disjoint_left.mp (hsep i j hij) (hs i hx) (mem_ball_self (by linarith))
  refine ⟨η,(fun i=>(β i).contDiff),(fun i=>(β i).hasCompactSupport),
    (fun i=>(hs i).trans (hinside i)),(fun i j hij=>(hsep i j hij).mono (hs i) (hs j)),hval,?_⟩
  intro i j
  by_cases hij:i=j
  · subst j
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have hd: fderiv ℝ (β i)=ᶠ[𝓝 (a i)]fderiv ℝ (fun _ : E=>(1:ℝ)):=
      (β i).eventuallyEq_one.fderiv
    filter_upwards [hd] with x hx
    ext l
    simp [η,smoothGradField,hx]
  · intro hj
    have hi:=hs i (smoothGrad_tsupport_subset (η i) hj)
    exact Set.disjoint_left.mp (hsep i j hij) hi (mem_ball_self (by linarith))

end PlanarArxiv.GroundStateEnergy
