import MatchingImplicitContraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarMatching.Implicit
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- The actual vertical derivative of the fixed-point residual is invertible
by its proved small perturbation of the identity. -/
theorem residual_partial_invertible {F : X×Z → Z} {x : X} {z : Z}
    (hF : DifferentiableAt ℝ F (x,z)) (hsmall : ‖fderiv ℝ F (x,z)‖≤1/2) :
    ((fderiv ℝ (fun y : X×Z=>y.2-F y) (x,z)).comp
      (ContinuousLinearMap.inr ℝ X Z)).IsInvertible := by
  let D := (fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inr ℝ X Z)
  have hD : ‖D‖<1 := by
    have hle : ‖D‖≤‖fderiv ℝ F (x,z)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := X) (F := Z)) (norm_nonneg _))
    linarith
  have hp : (fderiv ℝ (fun y : X×Z=>y.2-F y) (x,z)).comp
      (ContinuousLinearMap.inr ℝ X Z) = 1-D := by
    have ht := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,z))).sub hF.hasFDerivAt
    change (fderiv ℝ (Prod.snd-F) (x,z)).comp (ContinuousLinearMap.inr ℝ X Z)=1-D
    rw [ht.fderiv]
    ext v
    rfl
  rw [hp]
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one hD
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ Z u,?_⟩
  exact (show (ContinuousLinearEquiv.unitsEquiv ℝ Z u : Z →L[ℝ] Z)=(u : Z →L[ℝ] Z) from rfl).trans hu

/-- Genuine uniformly small C1 perturbations on a fixed ball construct a
unique C1 branch. Existence is proved by contraction and smoothness by the
native implicit-function theorem at the already constructed root, identified
with the branch by the proved uniqueness. -/
theorem exists_C1_fixed_branch [CompleteSpace X] {U : Set X} (hU : IsOpen U)
    {F : X×Z → Z} {r μ ε : ℝ} (hr : 0<r) (hμr : μ≤r/2) (hε : ε≤1/2)
    (hF : ∀ x∈U,∀ z∈closedBall (0:Z) r,ContDiffAt ℝ 1 F (x,z))
    (hval : ∀ x∈U,∀ z∈closedBall (0:Z) r,‖F (x,z)‖≤μ)
    (hder : ∀ x∈U,∀ z∈closedBall (0:Z) r,‖fderiv ℝ F (x,z)‖≤ε) :
    ∃ w : X → Z,∀ x∈U,‖w x‖≤μ ∧ w x∈ball 0 r ∧
      F (x,w x)=w x ∧ ContDiffAt ℝ 1 w x ∧
      ∀ z∈closedBall (0:Z) r,F (x,z)=z → z=w x := by
  classical
  have hex : ∀ x : X,∃ z : Z,x∈U → ‖z‖≤μ ∧ z∈ball 0 r ∧
      F (x,z)=z ∧ ∀ y∈closedBall (0:Z) r,F (x,y)=y → y=z := by
    intro x
    by_cases hx : x∈U
    · obtain ⟨z,hz⟩ := exists_unique_closed_fixed_of_small_C1 hr hμr
        (fun z hz=>(slice_fderiv_norm_le ((hF x hx z hz).differentiableAt (by norm_num))).1)
        (hval x hx)
        (fun z hz=>((slice_fderiv_norm_le ((hF x hx z hz).differentiableAt (by norm_num))).2).trans
          ((hder x hx z hz).trans hε))
      exact ⟨z,fun _=>hz⟩
    · exact ⟨0,fun hh=>False.elim (hx hh)⟩
  choose w hw using hex
  refine ⟨w,?_⟩
  intro x hx
  obtain ⟨hsize,hball,hfix,hunique⟩ := hw x hx
  have hwball : w x∈closedBall (0:Z) r := ball_subset_closedBall hball
  let Q : X×Z → Z := fun y=>y.2-F y
  have hQ : ContDiffAt ℝ 1 Q (x,w x) := contDiffAt_snd.sub (hF x hx (w x) hwball)
  have hQi : ((fderiv ℝ Q (x,w x)).comp (ContinuousLinearMap.inr ℝ X Z)).IsInvertible :=
    residual_partial_invertible ((hF x hx (w x) hwball).differentiableAt (by norm_num))
      ((hder x hx (w x) hwball).trans hε)
  let v := hQ.implicitFunction (by norm_num) hQi
  have hveq : v x=w x := hQ.implicitFunction_apply_self (by norm_num) hQi
  have hvC : ContDiffAt ℝ 1 v x := hQ.contDiffAt_implicitFunction (by norm_num) hQi
  have hvEq : ∀ᶠ y in 𝓝 x,F (y,v y)=v y := by
    have hh := hQ.eventually_apply_implicitFunction (by norm_num) hQi
    filter_upwards [hh] with y hy
    change v y-F (y,v y)=w x-F (x,w x) at hy
    rw [hfix,sub_self] at hy
    exact (sub_eq_zero.mp hy).symm
  have hvball : ∀ᶠ y in 𝓝 x,v y∈ball (0:Z) r :=
    hvC.continuousAt (isOpen_ball.mem_nhds (hveq.symm ▸ hball))
  have hagree : w =ᶠ[𝓝 x] v := by
    filter_upwards [hU.mem_nhds hx,hvball,hvEq] with y hy hb he
    exact ((hw y hy).2.2.2 (v y) (ball_subset_closedBall hb) he).symm
  exact ⟨hsize,hball,hfix,hvC.congr_of_eventuallyEq hagree,hunique⟩

end PlanarMatching.Implicit
