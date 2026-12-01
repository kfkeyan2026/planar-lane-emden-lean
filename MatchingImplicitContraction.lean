import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarMatching.Implicit
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem slice_fderiv_norm_le {F : X×Z → Z} {x : X} {z : Z}
    (hF : DifferentiableAt ℝ F (x,z)) :
    DifferentiableAt ℝ (fun w=>F (x,w)) z ∧
      ‖fderiv ℝ (fun w=>F (x,w)) z‖≤‖fderiv ℝ F (x,z)‖ := by
  have hp : HasFDerivAt (fun w : Z=>(x,w)) (ContinuousLinearMap.inr ℝ X Z) z := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have he : (0 : Z →L[ℝ] X).prod (ContinuousLinearMap.id ℝ Z)=ContinuousLinearMap.inr ℝ X Z := by
      ext w <;> rfl
    rw [he] at hh
    simpa only [id_eq] using hh
  have hh := hF.hasFDerivAt.comp z hp
  refine ⟨hh.differentiableAt,?_⟩
  have hfd : fderiv ℝ (fun w=>F (x,w)) z=(fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inr ℝ X Z) := by
    simpa only [Function.comp_def] using hh.fderiv
  rw [hfd]
  calc
    _ ≤ ‖fderiv ℝ F (x,z)‖*‖ContinuousLinearMap.inr ℝ X Z‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ F (x,z)‖*1 := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := X) (F := Z)) (norm_nonneg _)
    _ = _ := mul_one _

/-- Banach contraction on the actual closed ball constructs the unique
fixed point; its small value and interior location are conclusions. -/
theorem exists_unique_closed_fixed_of_small_C1 [CompleteSpace Z]
    {F : Z → Z} {r μ : ℝ} (hr : 0<r) (hμr : μ≤r/2)
    (hF : ∀ z∈closedBall (0:Z) r,DifferentiableAt ℝ F z)
    (hval : ∀ z∈closedBall (0:Z) r,‖F z‖≤μ)
    (hder : ∀ z∈closedBall (0:Z) r,‖fderiv ℝ F z‖≤1/2) :
    ∃ z : Z,‖z‖≤μ ∧ z∈ball 0 r ∧ F z=z ∧
      ∀ y∈closedBall (0:Z) r,F y=y → y=z := by
  have hlip : LipschitzOnWith (1/2) F (closedBall (0:Z) r) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le hF
    · intro z hz
      exact_mod_cast hder z hz
    · exact convex_closedBall _ _
  have hmap : MapsTo F (closedBall (0:Z) r) (closedBall (0:Z) r) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact (hval z hz).trans (by linarith)
  have hcontract : ContractingWith (1/2) (hmap.restrict F _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    exact hlip.dist_le_mul z z.property w w.property
  obtain ⟨z,hz,hfix,_,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hcontract (mem_closedBall_self hr.le)
    (edist_ne_top (0:Z) (F 0))
  have hsize : ‖z‖≤μ := by rw [← hfix]; exact hval z hz
  refine ⟨z,hsize,by rw [mem_ball,dist_zero_right]; linarith,hfix,?_⟩
  intro y hy hfy
  have hd := hlip.dist_le_mul y hy z hz
  rw [hfy,hfix] at hd
  have he : dist y z=0 := by norm_num at hd; nlinarith [dist_nonneg (x:=y) (y:=z)]
  exact dist_eq_zero.mp he

end PlanarMatching.Implicit
