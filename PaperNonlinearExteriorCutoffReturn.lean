import PaperNonlinearFiniteExteriorCutoff
import NonlinearExteriorJetData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.NonlinearFixedPoint RadialPower.ProjectionBoundaryRegularity
local notation "E" => PlanarPDE.Plane

/-- The two actual cutoff solutions return to the original correction
jets on the exterior, including boundary points of the original closure. -/
theorem actual_exterior_bound_of_cutoff {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hUD:UniqueDiffOn ℝ (closure Ω))
    {ξ:Fin N→E} {r α A:ℝ} {η u v:E→ℝ}
    (hone:∀x∈closure Ω,(∀i,r≤‖x-ξ i‖)→η=ᶠ[𝓝 x](fun _=>1))
    (hu:ActualC2HolderBound α (closure Ω) (fun x=>η x*u x) A)
    (hv:ActualC2HolderBound α (closure Ω) (fun x=>η x*v x) A) :
    ActualExteriorC2Bound Ω ξ r α u v (2*A) := by
  have he (w:E→ℝ) (x:E) (hx:x∈closure Ω) (hfar:∀i,r≤‖x-ξ i‖) :
      (fun y=>η y*w y)=ᶠ[𝓝 x] w := by
    filter_upwards [hone x hx hfar] with y hy
    rw [hy,one_mul]
  have hj (w:E→ℝ) (x:E) (hx:x∈closure Ω) (hfar:∀i,r≤‖x-ξ i‖) (n:ℕ) :
      iteratedFDerivWithin ℝ n (fun y=>η y*w y) (closure Ω) x=
        iteratedFDerivWithin ℝ n w (closure Ω) x :=
    ((he w x hx hfar).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
      (he w x hx hfar).self_of_nhds n
  have hU:=hu.iterated_jets hUD
  have hV:=hv.iterated_jets hUD
  apply actualExteriorC2Bound_of_closed hΩ hUD
  · intro x hx hfar
    exact ⟨(hu.1 x hx).congr_of_eventuallyEq_of_mem
      ((he u x hx hfar).symm.filter_mono nhdsWithin_le_nhds) hx,
      (hv.1 x hx).congr_of_eventuallyEq_of_mem
      ((he v x hx hfar).symm.filter_mono nhdsWithin_le_nhds) hx⟩
  · intro x hx hfar n hn
    have h1:=hU.1 x hx n hn
    have h2:=hV.1 x hx n hn
    rw [hj u x hx hfar n] at h1
    rw [hj v x hx hfar n] at h2
    linarith
  · intro x hx y hy hfar hfar' n hn
    have h1:=hU.2 x hx y hy n hn
    have h2:=hV.2 x hx y hy n hn
    rw [hj u x hx hfar n,hj u y hy hfar' n] at h1
    rw [hj v x hx hfar n,hj v y hy hfar' n] at h2
    nlinarith only [h1,h2]

theorem finiteExteriorCutoff_far_germ {N : ℕ} {ξ : Fin N → E} {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) {x : E} (hx : ∀ i, s ≤ ‖x - ξ i‖) :
    finiteExteriorCutoff ξ r hr=ᶠ[𝓝 x](fun _=>1) := by
  apply finiteExteriorCutoff_one_germ hr
  intro i
  rw [dist_eq_norm]
  linarith [hx i]

/-- A wider cutoff uses only the uncut values of a nested smaller cutoff. -/
theorem finiteExteriorCutoff_nested {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r)
    (hsep:∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) {x:E}
    (hx:finiteExteriorCutoff ξ r hr x≠0) :
    finiteExteriorCutoff ξ (r/4) (by positivity) x=1 := by
  apply finiteExteriorCutoff_one (by positivity)
  intro i
  have hdist : r/4≤dist x (ξ i) := le_of_not_gt
    (fun h=>hx (finiteExteriorCutoff_zero hr hsep h))
  linarith

end PlanarArxiv.Construction
