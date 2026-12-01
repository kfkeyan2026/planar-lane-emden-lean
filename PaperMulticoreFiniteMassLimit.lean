import PaperMulticoreSemilinearLimit
import ReversePohozaevFiniteMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE

/-- A uniform disk mass budget gives finite mass of the continuous entire
limit. No tightness or total-mass convergence is required. -/
theorem integrable_limit_from_uniform_ball_budget (f : ℕ→Plane→ℝ) (F : Plane→ℝ)
    (hF : Continuous F) (hFn : ∀x,0≤F x) {M : ℝ}
    (hcont : ∀R>0,∀ᶠn in atTop,ContinuousOn (f n) (closedBall 0 R))
    (hlim : ∀R>0,TendstoUniformlyOn f F atTop (closedBall 0 R))
    (hbudget : ∀R>0,∀ᶠn in atTop,(∫x in closedBall (0:Plane) R,f n x)≤M) :
    Integrable F ∧ (∫x,F x)≤M := by
  have hball (R : ℝ) (hR : 0<R) : (∫x in closedBall (0:Plane) R,F x)≤M := by
    let : IsFiniteMeasure (volume.restrict (closedBall (0:Plane) R)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hF.continuousOn
    have hb : ∀ᶠn in atTop,∀x∈closedBall (0:Plane) R,‖f n x‖≤B+1 :=
      (uniformContinuous_norm.comp_tendstoUniformlyOn (hlim R hR)).eventually_forall_le (by linarith : B<B+1) hB
    have hi : Tendsto (fun n=>∫x in closedBall (0:Plane) R,f n x) atTop
        (𝓝 (∫x in closedBall (0:Plane) R,F x)) := by
      apply tendsto_integral_filter_of_norm_le_const
        ((hcont R hR).mono fun _ hn=>hn.aestronglyMeasurable measurableSet_closedBall)
      · refine ⟨B+1,?_⟩
        filter_upwards [hb] with n hn
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact hn x hx
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact (hlim R hR).tendsto_at hx
    exact le_of_tendsto hi (hbudget R hR)
  let r : ℕ→ℝ := fun n=>(n:ℝ)+1
  have hr : Tendsto r atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hcover : AECover volume atTop (fun n=>closedBall (0:Plane) (r n)) := aecover_closedBall hr
  have hi : Integrable F := by
    apply hcover.integrable_of_integral_bounded_of_nonneg_ae M
    · intro n
      exact hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    · exact Eventually.of_forall hFn
    · exact Eventually.of_forall fun n=>hball (r n) (by dsimp [r]; positivity)
  exact ⟨hi,le_of_tendsto (hcover.integral_tendsto_of_countably_generated hi)
    (Eventually.of_forall fun n=>hball (r n) (by dsimp [r]; positivity))⟩

end PlanarArxiv.Multicore
