import DiskEndpointInnerLocalC2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner
local notation "E" => RadialLaplacian.Plane

theorem pairC2Distance_triangle {p q τ σ γ : ℝ} (a : PowerSolution p q τ)
    (b : EndpointRadial.Solution σ) (c : EndpointRadial.Solution γ) (x : E) :
    pairC2Distance a c x ≤ pairC2Distance a b x+EndpointRadial.pairC2Distance b c x := by
  have hvz := abs_sub_le (a.z ‖x‖) (b.z ‖x‖) (c.z ‖x‖)
  have hvw := abs_sub_le (a.w ‖x‖) (b.w ‖x‖) (c.w ‖x‖)
  have hdz := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fun y:E => a.z ‖y‖) x)
    (fderiv ℝ (fun y:E => b.z ‖y‖) x) (fderiv ℝ (fun y:E => c.z ‖y‖) x)
  have hdw := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fun y:E => a.w ‖y‖) x)
    (fderiv ℝ (fun y:E => b.w ‖y‖) x) (fderiv ℝ (fun y:E => c.w ‖y‖) x)
  have hhz := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ (fun y:E => a.z ‖y‖)) x)
    (fderiv ℝ (fderiv ℝ (fun y:E => b.z ‖y‖)) x) (fderiv ℝ (fderiv ℝ (fun y:E => c.z ‖y‖)) x)
  have hhw := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ (fun y:E => a.w ‖y‖)) x)
    (fderiv ℝ (fderiv ℝ (fun y:E => b.w ‖y‖)) x) (fderiv ℝ (fderiv ℝ (fun y:E => c.w ‖y‖)) x)
  unfold pairC2Distance EndpointRadial.pairC2Distance
  linarith only [hvz,hvw,hdz,hdw,hhz,hhw]

theorem joint_local_C2_bound (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀p q τ σ : ℝ,
      1 < p → 1 < q → 1/p ≤ δ → 1/q ≤ δ → 0 ≤ τ → τ ≤ T → 0 ≤ σ →
      ∀a : PowerSolution p q τ, ∀b : EndpointRadial.Solution σ,
      ∀x:E,‖x‖ ≤ R → pairC2Distance a b x ≤ K*(1/p+1/q+|τ-σ|) := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := local_C2_bound T R hT hR
  let D := EndpointRadial.parameterC2Constant T R
  have hD : 0 < D := (EndpointRadial.parameter_constants_pos hT hR).2.2
  refine ⟨δ,C+D,hδ,by positivity,?_⟩
  intro p q τ σ hp hq hpd hqd hτ hτT hσ a b x hx
  let c := EndpointRadial.globalSolution τ hτ
  have hfirst := hbound p q τ hp hq hpd hqd hτ hτT a c x hx
  have hsecond := EndpointRadial.planar_C2_parameter_uniform_bound c b hτ hσ hτT hR x hx
  have htriangle := pairC2Distance_triangle a c b x
  change EndpointRadial.pairC2Distance c b x ≤ D*|τ-σ| at hsecond
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  nlinarith [mul_nonneg hC.le (abs_nonneg (τ-σ)),mul_nonneg hD.le (show 0 ≤ 1/p+1/q by positivity)]

/-- Convergence of actual finite central systems in the complete planar C2
topology on each fixed ball, including a limit parameter equal to zero. -/
theorem joint_local_C2_tendsto (p q τ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hτ : ∀n,0 ≤ τ n) {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto τ atTop (𝓝 σ))
    (a : ∀n,PowerSolution (p n) (q n) (τ n)) (b : EndpointRadial.Solution σ)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n in atTop,∀x:E,‖x‖ ≤ R → pairC2Distance (a n) b x < ε := by
  obtain ⟨δ,K,hδ,hK,hbound⟩ := joint_local_C2_bound (σ+1) R (by linarith) hR
  have hpi : Tendsto (fun n => 1/p n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hp
  have hqi : Tendsto (fun n => 1/q n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hq
  have hti : Tendsto (fun n => |τ n-σ|) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,abs_zero] using (ht.sub_const σ).abs
  have herr : Tendsto (fun n => K*(1/p n+1/q n+|τ n-σ|)) atTop (𝓝 (0:ℝ)) := by
    simpa only [add_zero,mul_zero] using ((hpi.add hqi).add hti).const_mul K
  filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1,
    hpi.eventually (gt_mem_nhds hδ),hqi.eventually (gt_mem_nhds hδ),
    ht.eventually (gt_mem_nhds (lt_add_one σ)),herr.eventually (gt_mem_nhds hε)]
    with n hpn hqn hpd hqd htn hen
  intro x hx
  exact (hbound (p n) (q n) (τ n) σ hpn hqn hpd.le hqd.le (hτ n) htn.le hσ (a n) b x hx).trans_lt hen

end DiskEndpointInner

