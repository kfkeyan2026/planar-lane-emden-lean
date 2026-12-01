import DiskEndpointInnerLocalSources
import DiskEndpointInnerJointC2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

/-- The unweighted second source converges even when tau tends to zero;
there is no division by the moving central parameter. -/
theorem joint_unweighted_z_source_tendsto (p q τ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hτ : ∀n,0 ≤ τ n) {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto τ atTop (𝓝 σ))
    (a : ∀n,PowerSolution (p n) (q n) (τ n)) (b : EndpointRadial.Solution σ)
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => powerSource (q n) ((a n).z r)) atTop (𝓝 (Real.exp (b.z r))) := by
  let e : RadialLaplacian.Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have hnorm : ‖r • e‖ = r := by rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg hr]
  have hval : Tendsto (fun n => (a n).z r) atTop (𝓝 (b.z r)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [joint_local_C2_tendsto p q τ hp hq hτ hσ ht a b hr hε] with n hn
    have hh := hn (r • e) hnorm.le
    have hvalue : |(a n).z r-b.z r| ≤ pairC2Distance (a n) b (r • e) := by
      unfold pairC2Distance
      rw [hnorm]
      linarith only [abs_nonneg ((a n).w r-b.w r),
        norm_nonneg (fderiv ℝ (fun y : RadialLaplacian.Plane => (a n).z ‖y‖) (r • e)-fderiv ℝ (fun y : RadialLaplacian.Plane => b.z ‖y‖) (r • e)),
        norm_nonneg (fderiv ℝ (fun y : RadialLaplacian.Plane => (a n).w ‖y‖) (r • e)-fderiv ℝ (fun y : RadialLaplacian.Plane => b.w ‖y‖) (r • e)),
        norm_nonneg (fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => (a n).z ‖y‖)) (r • e)-fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.z ‖y‖)) (r • e)),
        norm_nonneg (fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => (a n).w ‖y‖)) (r • e)-fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.w ‖y‖)) (r • e))]
    simpa only [Real.dist_eq] using hvalue.trans_lt hh
  have hi : Tendsto (fun n => 1/q n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hq
  have hseq : Tendsto (fun n => (1/q n,(a n).z r)) atTop
      (𝓝[{x : ℝ×ℝ | 0 ≤ x.1}] (0,b.z r)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hi.prodMk_nhds hval,?_⟩
    filter_upwards [hq.eventually_gt_atTop 0] with n hn
    exact (one_div_pos.mpr hn).le
  have hh := (parameterPower_contDiffWithinAt_zero (b.z r)).continuousWithinAt.tendsto.comp hseq
  simp only [parameterPower_zero,Function.comp_def] at hh
  apply hh.congr'
  filter_upwards [hq.eventually_gt_atTop 0] with n hn
  exact parameterPower_inverse_eq_source hn ((a n).z r)

/-- Actual positive-part sources converge at each radius when the central
parameter moves, including the Gaussian endpoint. -/
theorem joint_source_tendsto (p q τ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hτ : ∀n,0 ≤ τ n) {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto τ atTop (𝓝 σ))
    (a : ∀n,PowerSolution (p n) (q n) (τ n)) (b : EndpointRadial.Solution σ)
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => powerSource (p n) ((a n).w r)) atTop (𝓝 (Real.exp (b.w r))) ∧
    Tendsto (fun n => τ n*powerSource (q n) ((a n).z r)) atTop (𝓝 (σ*Real.exp (b.z r))) := by
  let T := σ+1
  have hT : 0 ≤ T := by dsimp [T]; linarith
  obtain ⟨δ,K,hδ,hK,hbound⟩ := local_source_bound T r hT hr
  let D := (1+T)*(r^2*Real.exp ((1+T)*r^2))+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpi : Tendsto (fun n => 1/p n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hp
  have hqi : Tendsto (fun n => 1/q n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hq
  have hti : Tendsto (fun n => |τ n-σ|) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,abs_zero] using (ht.sub_const σ).abs
  have herr : Tendsto (fun n => K*(1/p n+1/q n)+D*|τ n-σ|) atTop (𝓝 (0:ℝ)) := by
    simpa only [add_zero,mul_zero] using ((hpi.add hqi).const_mul K).add (hti.const_mul D)
  have hsmall : ∀ε>0,∀ᶠn in atTop,
      |powerSource (p n) ((a n).w r)-Real.exp (b.w r)|+
      |τ n*powerSource (q n) ((a n).z r)-σ*Real.exp (b.z r)| < ε := by
    intro ε hε
    filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0,
      hpi.eventually (gt_mem_nhds hδ),hqi.eventually (gt_mem_nhds hδ),
      ht.eventually (gt_mem_nhds (lt_add_one σ)),herr.eventually (gt_mem_nhds hε)]
      with n hpn hqn hpd hqd htn hen
    let c := EndpointRadial.globalSolution (τ n) (hτ n)
    have hs := hbound (p n) (q n) (τ n) hpn hqn hpd.le hqd.le (hτ n) htn.le
      (a n) c r ⟨hr,le_rfl⟩
    simp only [neg_sub_neg,abs_sub_comm (Real.exp (c.w r)),
      abs_sub_comm (τ n*Real.exp (c.z r))] at hs
    have hv := EndpointRadial.solution_parameter_bound c b (hτ n) hσ htn.le hr
    have hw := exp_difference_le (c.central_bounds (hτ n) r hr).2
      (b.central_bounds hσ r hr).2
    rw [Real.exp_zero,one_mul] at hw
    have hz := EndpointRadial.scaled_exp_difference (sigma:=σ) (hτ n)
      (c.central_bounds (hτ n) r hr).1 (b.central_bounds hσ r hr).1
    have hmul := mul_le_mul_of_nonneg_left hv hT
    have hm := mul_le_mul_of_nonneg_right htn.le (abs_nonneg (c.z r-b.z r))
    have hsw := abs_sub_le (powerSource (p n) ((a n).w r)) (Real.exp (c.w r)) (Real.exp (b.w r))
    have hsz := abs_sub_le (τ n*powerSource (q n) ((a n).z r))
      (τ n*Real.exp (c.z r)) (σ*Real.exp (b.z r))
    dsimp only [D] at hen
    nlinarith [abs_nonneg (c.z r-b.z r),abs_nonneg (c.w r-b.w r),
      mul_nonneg hT (abs_nonneg (c.w r-b.w r))]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with n hn
    rw [Real.dist_eq]
    linarith [abs_nonneg (τ n*powerSource (q n) ((a n).z r)-σ*Real.exp (b.z r))]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with n hn
    rw [Real.dist_eq]
    linarith [abs_nonneg (powerSource (p n) ((a n).w r)-Real.exp (b.w r))]

/-- The two genuine finite-radius flux integrals converge. The proof uses
the actual pointwise source convergence and bounded local sources. -/
theorem joint_radial_sources_tendsto (p q τ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hτ : ∀n,0 ≤ τ n) {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto τ atTop (𝓝 σ))
    (a : ∀n,PowerSolution (p n) (q n) (τ n)) (b : EndpointRadial.Solution σ)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => radialMass (fun r => powerSource (p n) ((a n).w r)) R)
      atTop (𝓝 (radialMass (fun r => Real.exp (b.w r)) R)) ∧
    Tendsto (fun n => radialMass (fun r => τ n*powerSource (q n) ((a n).z r)) R)
      atTop (𝓝 (radialMass (fun r => σ*Real.exp (b.z r)) R)) := by
  have hmeas (n : ℕ) (hpn : 0 < p n) (hqn : 0 < q n) :
      AEStronglyMeasurable (fun r => r*powerSource (p n) ((a n).w r)) (volume.restrict (Ioc 0 R)) ∧
      AEStronglyMeasurable (fun r => r*(τ n*powerSource (q n) ((a n).z r))) (volume.restrict (Ioc 0 R)) := by
    constructor
    · exact (continuousOn_id.mul ((powerSource_continuous hpn).comp_continuousOn
        ((a n).equation_w.continuous.mono (fun _ hr => hr.1.le)))).aestronglyMeasurable measurableSet_Ioc
    · exact (continuousOn_id.mul (continuousOn_const.mul
        ((powerSource_continuous hqn).comp_continuousOn
          ((a n).equation_z.continuous.mono (fun _ hr => hr.1.le))))).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᶠn in atTop,∀ᵐr ∂volume.restrict (Ioc 0 R),
      ‖r*powerSource (p n) ((a n).w r)‖ ≤ R ∧
      ‖r*(τ n*powerSource (q n) ((a n).z r))‖ ≤ R*(σ+1) := by
    filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0,
      ht.eventually (gt_mem_nhds (lt_add_one σ))] with n hpn hqn htn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hw := (powerSource_le_exp hpn ((a n).w r)).trans
      (Real.exp_le_one_iff.mpr ((a n).central_bounds (hτ n) r hr.1.le).2)
    have hz := (powerSource_le_exp hqn ((a n).z r)).trans
      (Real.exp_le_one_iff.mpr ((a n).central_bounds (hτ n) r hr.1.le).1)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.1.le (powerSource_nonneg _ _)),
      abs_of_nonneg (mul_nonneg hr.1.le (mul_nonneg (hτ n) (powerSource_nonneg _ _)))]
    constructor
    · exact (mul_le_mul_of_nonneg_left hw hr.1.le).trans (by simpa using hr.2)
    · calc
        r*(τ n*powerSource (q n) ((a n).z r)) ≤ r*τ n := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hz (hτ n)) hr.1.le
        _ ≤ R*(σ+1) := mul_le_mul hr.2 htn.le (hτ n) hR
  have hlim : ∀ᵐr ∂volume.restrict (Ioc 0 R),
      Tendsto (fun n => r*powerSource (p n) ((a n).w r)) atTop (𝓝 (r*Real.exp (b.w r))) ∧
      Tendsto (fun n => r*(τ n*powerSource (q n) ((a n).z r))) atTop (𝓝 (r*(σ*Real.exp (b.z r)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hh := joint_source_tendsto p q τ hp hq hτ hσ ht a b hr.1.le
    exact ⟨hh.1.const_mul r,hh.2.const_mul r⟩
  have hm : ∀ᶠn in atTop,0 < p n ∧ 0 < q n := (hp.eventually_gt_atTop 0).and (hq.eventually_gt_atTop 0)
  constructor
  · have hh := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => R)
      (hm.mono fun n hn => (hmeas n hn.1 hn.2).1)
      (hbound.mono fun _ hn => hn.mono fun _ hr => hr.1)
      (integrableOn_const (s:=Ioc (0:ℝ) R) (hs:=by simp)) (hlim.mono fun _ hr => hr.1)
    simpa only [radialMass,intervalIntegral.integral_of_le hR] using hh
  · have hh := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => R*(σ+1))
      (hm.mono fun n hn => (hmeas n hn.1 hn.2).2)
      (hbound.mono fun _ hn => hn.mono fun _ hr => hr.2)
      (integrableOn_const (s:=Ioc (0:ℝ) R) (hs:=by simp)) (hlim.mono fun _ hr => hr.2)
    simpa only [radialMass,intervalIntegral.integral_of_le hR] using hh

end DiskEndpointInner
