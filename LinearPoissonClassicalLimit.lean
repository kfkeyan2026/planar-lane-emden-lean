import LinearPoissonLimitDistribution
import LinearDistributionC1Classical
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual locally uniform products converge locally uniformly. The required
uniform factor bounds are derived from the continuous limits on each compact ball. -/
theorem local_uniform_product {a v:ℕ→E→ℝ} {A V:E→ℝ}
    (hA:Continuous A) (hV:Continuous V)
    (ha:∀R:ℝ,TendstoUniformlyOn a A atTop (closedBall 0 R))
    (hv:∀R:ℝ,TendstoUniformlyOn v V atTop (closedBall 0 R)) :
    ∀R:ℝ,TendstoUniformlyOn (fun n x=>a n x*v n x)
      (fun x=>A x*V x) atTop (closedBall 0 R) := by
  intro R
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hV.continuousOn
  have hab:∀ᶠn in atTop,∀x∈closedBall (0:E) R,‖a n x‖≤B+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn (ha R)).eventually_forall_le
      (by linarith : B<B+1) hB
  have hvb:∀ᶠn in atTop,∀x∈closedBall (0:E) R,‖v n x‖≤D+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn (hv R)).eventually_forall_le
      (by linarith : D<D+1) hD
  let K:Set (ℝ×ℝ) := closedBall 0 (B+1) ×ˢ closedBall 0 (D+1)
  have hK:IsCompact K := (isCompact_closedBall (0:ℝ) (B+1)).prod
    (isCompact_closedBall (0:ℝ) (D+1))
  have hmap:∀ᶠn in atTop,∀x∈closedBall (0:E) R,(a n x,v n x)∈K := by
    filter_upwards [hab,hvb] with n hn hm x hx
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hn x hx,
      by simpa only [mem_closedBall,dist_zero_right] using hm x hx⟩
  have hlim:∀x∈closedBall (0:E) R,(A x,V x)∈K := by
    intro x hx
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using (hB x hx).trans (by linarith : B≤B+1),
      by simpa only [mem_closedBall,dist_zero_right] using (hD x hx).trans (by linarith : D≤D+1)⟩
  have hp:=((ha R).prodMk (hv R)).seq_tendstoUniformlyOn
    (fun n:ℕ=>(n,n)) (tendsto_id.prodMk tendsto_id)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hmap hlim
    (hK.uniformContinuousOn_of_continuous (continuous_fst.mul continuous_snd).continuousOn) hp

/-- The same continuous local uniform limit is genuinely C2 and solves the
limiting Poisson equation. All equations are obtained from the approximating sequence. -/
theorem poisson_local_uniform_limit_classical
    (u f:ℕ→E→ℝ) {U F:E→ℝ} (hU:Continuous U) (hF:ContDiff ℝ 1 F)
    (hlu:∀R:ℝ,TendstoUniformlyOn u U atTop (closedBall 0 R))
    (hlf:∀R:ℝ,TendstoUniformlyOn f F atTop (closedBall 0 R))
    (hreg:∀R:ℝ,0<R→∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (f n) (volume.restrict (ball 0 R)) ∧
      ∀x∈ball (0:E) R,-Laplacian.laplacian (u n) x=f n x) :
    ContDiff ℝ 2 U ∧ ∀x,-Laplacian.laplacian U x=F x :=
  continuous_distribution_C1_forcing_classical hU hF
    (poisson_local_uniform_limit_distribution u f hU hF.continuous hlu hlf hreg)

/-- Genuine coupled equations pass to the same C1 limits and improve them to
C2. Forcing convergence is derived from the separate coefficient, solution and
additive-source convergences; no limiting PDE is an input. -/
theorem coupled_local_uniform_limit_classical
    (u v a b s t:ℕ→E→ℝ) {U V A B S T:E→ℝ}
    (hU:ContDiff ℝ 1 U) (hV:ContDiff ℝ 1 V)
    (hA:ContDiff ℝ 1 A) (hB:ContDiff ℝ 1 B)
    (hS:ContDiff ℝ 1 S) (hT:ContDiff ℝ 1 T)
    (hlu:∀R:ℝ,TendstoUniformlyOn u U atTop (closedBall 0 R))
    (hlv:∀R:ℝ,TendstoUniformlyOn v V atTop (closedBall 0 R))
    (hla:∀R:ℝ,TendstoUniformlyOn a A atTop (closedBall 0 R))
    (hlb:∀R:ℝ,TendstoUniformlyOn b B atTop (closedBall 0 R))
    (hls:∀R:ℝ,TendstoUniformlyOn s S atTop (closedBall 0 R))
    (hlt:∀R:ℝ,TendstoUniformlyOn t T atTop (closedBall 0 R))
    (hreg:∀R:ℝ,0<R→∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧
      ContDiffOn ℝ 2 (v n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun x=>a n x*v n x+s n x) (volume.restrict (ball 0 R)) ∧
      AEStronglyMeasurable (fun x=>b n x*u n x+t n x) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (u n) x=a n x*v n x+s n x) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (v n) x=b n x*u n x+t n x)) :
    ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀x,-Laplacian.laplacian U x=A x*V x+S x) ∧
      (∀x,-Laplacian.laplacian V x=B x*U x+T x) := by
  have hf:=local_uniform_product hA.continuous hV.continuous hla hlv
  have hg:=local_uniform_product hB.continuous hU.continuous hlb hlu
  have huc:=poisson_local_uniform_limit_classical u
    (fun n x=>a n x*v n x+s n x) hU.continuous ((hA.mul hV).add hS)
    hlu (fun R=>(hf R).add (hls R))
    (fun R hR=>(hreg R hR).mono (fun _ hn=>⟨hn.1,hn.2.2.1,hn.2.2.2.2.1⟩))
  have hvc:=poisson_local_uniform_limit_classical v
    (fun n x=>b n x*u n x+t n x) hV.continuous ((hB.mul hU).add hT)
    hlv (fun R=>(hg R).add (hlt R))
    (fun R hR=>(hreg R hR).mono (fun _ hn=>⟨hn.2.1,hn.2.2.2.1,hn.2.2.2.2.2⟩))
  exact ⟨huc.1,hvc.1,huc.2,hvc.2⟩

end RadialPower.ProjectedLinear
