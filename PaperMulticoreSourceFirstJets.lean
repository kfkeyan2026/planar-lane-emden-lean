import PaperMulticoreSemilinearLimit
import ResidualPhysicalPower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE RadialPower RadialPower.ProjectedLinear RadialPower.Residual

/-- Locally uniform scalar multiplication, including continuous-linear-map
valued first jets. Compact bounds are consequences of the limit functions. -/
theorem local_uniform_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] {a : ℕ → Plane → ℝ} {v : ℕ → Plane → F} {A : Plane → ℝ} {V : Plane → F}
    (hA : Continuous A) (hV : Continuous V)
    (ha : ∀ R : ℝ, TendstoUniformlyOn a A atTop (closedBall 0 R))
    (hv : ∀ R : ℝ, TendstoUniformlyOn v V atTop (closedBall 0 R)) :
    ∀ R : ℝ, TendstoUniformlyOn (fun n x => a n x • v n x)
      (fun x => A x • V x) atTop (closedBall 0 R) := by
  intro R
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hV.continuousOn
  have hab : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:Plane) R, ‖a n x‖ ≤ B+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn (ha R)).eventually_forall_le (by linarith : B<B+1) hB
  have hvb : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:Plane) R, ‖v n x‖ ≤ D+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn (hv R)).eventually_forall_le (by linarith : D<D+1) hD
  let K : Set (ℝ×F) := closedBall 0 (B+1) ×ˢ closedBall 0 (D+1)
  have hK : IsCompact K := (isCompact_closedBall (0:ℝ) (B+1)).prod (isCompact_closedBall (0:F) (D+1))
  have hmap : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:Plane) R, (a n x,v n x) ∈ K := by
    filter_upwards [hab,hvb] with n hn hm x hx
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hn x hx,
      by simpa only [mem_closedBall,dist_zero_right] using hm x hx⟩
  have hlim : ∀ x ∈ closedBall (0:Plane) R, (A x,V x) ∈ K := by
    intro x hx
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using (hB x hx).trans (by linarith : B≤B+1),
      by simpa only [mem_closedBall,dist_zero_right] using (hD x hx).trans (by linarith : D≤D+1)⟩
  have hp := ((ha R).prodMk (hv R)).seq_tendstoUniformlyOn
    (fun n:ℕ => (n,n)) (tendsto_id.prodMk tendsto_id)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hmap hlim
    (hK.uniformContinuousOn_of_continuous (continuous_fst.smul continuous_snd).continuousOn) hp

/-- The genuine scalar derivative of the power source converges locally
uniformly. This uses an exponent p−1 and the exact shifted normalization. -/
theorem power_source_derivative_locally_uniform {p : ℕ → ℝ} {v : ℕ → Plane → ℝ} {V : Plane → ℝ}
    (hpt : Tendsto p atTop atTop) (hV : Continuous V)
    (hv : ∀ R : ℝ, TendstoUniformlyOn v V atTop (closedBall 0 R)) :
    ∀ R : ℝ, TendstoUniformlyOn (fun n y => (max (1+v n y/p n) 0)^(p n-1))
      (fun y => Real.exp (V y)) atTop (closedBall 0 R) := by
  have hc : Tendsto (fun n => (p n-1)/p n) atTop (𝓝 1) := by
    have hh : Tendsto (fun n => 1-1/p n) atTop (𝓝 (1:ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (hpt.const_div_atTop 1)
    apply hh.congr'
    filter_upwards [hpt.eventually_gt_atTop 1] with n hn
    have hp : p n ≠ 0 := by linarith
    field_simp
  have hcU : ∀ R : ℝ, TendstoUniformlyOn (fun n (_:Plane) => (p n-1)/p n)
      (fun _ => (1:ℝ)) atTop (closedBall 0 R) := fun R => hc.tendstoUniformlyOn_const _
  have hw := local_uniform_product continuous_const hV hcU hv
  have hw' : ∀ R : ℝ, TendstoUniformlyOn (fun n y => ((p n-1)/p n)*v n y) V atTop (closedBall 0 R) := by
    intro R
    simpa only [one_mul] using hw R
  have ht : Tendsto (fun n => p n-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hpt
  have hs := power_source_locally_uniform ht hV hw'
  intro R
  apply (hs R).congr
  filter_upwards [hpt.eventually_gt_atTop 1] with n hn y _hy
  have hp : p n ≠ 0 := by linarith
  have hp1 : p n-1 ≠ 0 := by linarith
  dsimp [powerSource]
  congr 2
  field_simp

/-- Locally C¹ convergent actual fields have locally C¹ convergent
nonlinear power sources; the derivatives are the real Frechet derivatives. -/
theorem power_source_first_jets_locally_uniform {p : ℕ → ℝ} {v : ℕ → Plane → ℝ} {V : Plane → ℝ}
    (hpt : Tendsto p atTop atTop) (hV : ContDiff ℝ 1 V)
    (hv : ∀ R : ℝ, TendstoUniformlyOn v V atTop (closedBall 0 R))
    (hdv : ∀ R : ℝ, TendstoUniformlyOn (fun n => fderiv ℝ (v n)) (fderiv ℝ V) atTop (closedBall 0 R))
    (hreg : ∀ R > 0, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (v n) (ball 0 (2*R))) :
    ∀ R > 0, TendstoUniformlyOn (fun n => fderiv ℝ (fun y => powerSource (p n) (v n y)))
      (fderiv ℝ (fun y => Real.exp (V y))) atTop (closedBall 0 R) := by
  have hc := power_source_derivative_locally_uniform hpt hV.continuous hv
  have hh := local_uniform_smul (Real.continuous_exp.comp hV.continuous)
    (hV.continuous_fderiv (by norm_num)) hc hdv
  intro R hR
  have hlim : (fun y => Real.exp (V y) • fderiv ℝ V y) = fderiv ℝ (fun y => Real.exp (V y)) := by
    funext y
    exact ((Real.hasDerivAt_exp (V y)).comp_hasFDerivAt y
      ((hV.differentiable (by norm_num)) y).hasFDerivAt).fderiv.symm
  simp only [Function.comp_def] at hh
  rw [hlim] at hh
  apply (hh R).congr
  filter_upwards [hreg R hR,hpt.eventually_gt_atTop 1] with n hn hp y hy
  have hy' : y ∈ ball (0:Plane) (2*R) :=
    (closedBall_subset_ball (by linarith : R<2*R)) hy
  exact ((powerSource_hasDerivAt hp (v n y)).comp_hasFDerivAt y
    ((hn.contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt).fderiv.symm

end PlanarArxiv.Multicore
