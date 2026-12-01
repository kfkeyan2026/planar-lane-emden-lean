import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.TietzeExtension
import Mathlib

set_option autoImplicit false
set_option warningAsError true
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace EndpointExhaustion

/-- The literal unit bounded-Lipschitz test class on a compact metric set. -/
def boundedLipschitzTests (X:Type*) [MetricSpace X] : Set (X →ᵇ ℝ) :=
  {f | ‖f‖ ≤ 1 ∧ ∀x y, dist (f x) (f y) ≤ dist x y}

theorem boundedLipschitzTests_isClosed {X:Type*} [MetricSpace X] :
    IsClosed (boundedLipschitzTests X) := by
  apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
  change IsClosed {f : X →ᵇ ℝ | ∀x y, dist (f x) (f y) ≤ dist x y}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro y
  exact isClosed_le
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.dist
      (BoundedContinuousFunction.lipschitz_eval_const y).continuous) continuous_const

theorem boundedLipschitzTests_isCompact {X:Type*} [MetricSpace X] [CompactSpace X] :
    IsCompact (boundedLipschitzTests X) := by
  apply BoundedContinuousFunction.arzela_ascoli₂ (Icc (-1:ℝ) 1) isCompact_Icc
    (boundedLipschitzTests X) boundedLipschitzTests_isClosed
  · intro f x hf
    exact abs_le.mp ((f.norm_coe_le_norm x).trans hf.1)
  · intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy f
    exact (f.property.2 x y).trans_lt (by simpa only [dist_comm x y] using hy)

instance boundedLipschitzTests_compactSpace {X:Type*} [MetricSpace X] [CompactSpace X] :
    CompactSpace (boundedLipschitzTests X) :=
  isCompact_iff_compactSpace.mp boundedLipschitzTests_isCompact

/-- Fixed-test convergence extends to a varying uniformly convergent test
under a genuine common integral-mass bound. -/
theorem varying_test_convergence {X:Type*} [TopologicalSpace X]
    (F:ℕ→(X →ᵇ ℝ)→ℝ) {f:ℕ→(X →ᵇ ℝ)} {f₀:X →ᵇ ℝ} {M L:ℝ}
    (hf:Tendsto f atTop (𝓝 f₀))
    (hfixed:Tendsto (fun n=>F n f₀) atTop (𝓝 L))
    (hbound:∀ᶠn in atTop,∀g h:X →ᵇ ℝ,|F n g-F n h|≤M*‖g-h‖) :
    Tendsto (fun n=>F n (f n)) atTop (𝓝 L) := by
  have hnorm:Tendsto (fun n=>M*‖f n-f₀‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((hf.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => f₀) atTop (𝓝 f₀))).norm).const_mul M
  have hd:Tendsto (fun n=>F n (f n)-F n f₀) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hnorm
    filter_upwards [hbound] with n hn
    simpa only [Real.norm_eq_abs] using hn (f n) f₀
  simpa only [sub_add_cancel,zero_add] using hd.add hfixed

/-- A bounded continuous test on the closed physical domain has an actual
ambient extension, allowing reuse of the established ambient weak limits. -/
theorem closed_test_ambient_extension {X:Type*} [TopologicalSpace X] [NormalSpace X]
    {K:Set X} (hK:IsClosed K) (f:K →ᵇ ℝ) :
    ∃g:X →ᵇ ℝ,‖g‖=‖f‖ ∧ ∀x:K,g x=f x := by
  obtain ⟨g,hg,he⟩:=f.exists_norm_eq_domRestrict_eq_of_closed hK
  refine ⟨g,hg,?_⟩
  intro x
  exact congrArg (fun h:K →ᵇ ℝ=>h x) he

end EndpointExhaustion
