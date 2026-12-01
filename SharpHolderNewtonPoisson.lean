import SharpPlaneNewtonHolder
import LinearNewtonPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem compact_holder_newtonPotential_contDiff {f : V → ℝ}
    (hcf : HasCompactSupport f) {α K : ℝ≥0}
    (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α < 1) :
    ContDiff ℝ 2 (newtonPotential f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N,C,hN,_,he⟩ := plane_newtonPotential_C2_holder_extension
    (isBounded_closedBall (x := x) (r := 1)) hcf hf hα hα1
  apply hN.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
  exact (he (ball_subset_closedBall hy)).symm

theorem compact_holder_newtonPotential_hessian {f : V → ℝ}
    (hcf : HasCompactSupport f) {α K : ℝ≥0}
    (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α < 1)
    {S : Set V} (hS : Bornology.IsBounded S) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ 2 (newtonPotential f)) S := by
  obtain ⟨R,hR,hball⟩ := hS.subset_closedBall_lt 0 (0:V)
  obtain ⟨N,C,_,hH,he⟩ := plane_newtonPotential_C2_holder_extension
    (isBounded_closedBall (x := (0:V)) (r := R+1)) hcf hf hα hα1
  have hid (x : V) (hx : x∈S) :
      iteratedFDeriv ℝ 2 N x = iteratedFDeriv ℝ 2 (newtonPotential f) x := by
    have hxR : ‖x‖≤R := by simpa using hball hx
    have hxB : x∈ball (0:V) (R+1) := by simpa using (show ‖x‖<R+1 by linarith)
    have hg : N =ᶠ[𝓝 x] newtonPotential f := by
      filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
      exact he (ball_subset_closedBall hy)
    exact (hg.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds
  refine ⟨C,?_⟩
  intro x hx y hy
  rw [← hid x hx, ← hid y hy]
  exact hH x y

/-- Holder forcing, without a C1 forcing hypothesis, gives the actual pointwise
Poisson equation for the literal Newton integral. -/
theorem compact_holder_newtonPotential_poisson {f : V → ℝ}
    (hcf : HasCompactSupport f) {α K : ℝ≥0}
    (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α < 1) (x : V) :
    -Laplacian.laplacian (newtonPotential f) x = f x := by
  have hN := compact_holder_newtonPotential_contDiff hcf hf hα hα1
  have hfc := hf.continuous hα
  obtain ⟨R,hR,hs⟩ := hcf.isCompact.isBounded.subset_closedBall_lt (‖x‖+1) (0:V)
  have hR0 : 0<R := by linarith [norm_nonneg x]
  have hsup : ∀ᵐ y ∂volume,y∉closedBall (0:V) R → f y=0 :=
    ae_of_all _ (fun y hy => image_eq_zero_of_notMem_tsupport (fun ht => hy (hs ht)))
  have hpoint := classical_poisson_of_smooth_tests isOpen_ball isBounded_ball hN hfc
    (fun φ hφ => newton_extension_smooth_test isOpen_ball isBounded_ball hR0
      ball_subset_closedBall (hfc.integrable_of_hasCompactSupport hcf) hsup
      (hN.of_le (by norm_num)) (fun _ _ => rfl)
      (contDiffWitness isOpen_ball isBounded_ball (hN.of_le (by norm_num))) hφ)
  apply hpoint
  simp only [mem_ball,dist_zero_right]
  linarith [norm_nonneg x]

end RadialPower.SharpSchauder
