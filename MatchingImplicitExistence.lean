import MatchingImplicitTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarMatching.Implicit
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Quantitative implicit existence for the genuine perturbed linear
equation. A branch is constructed, rather than supplied, and uniqueness is
proved throughout the stated fixed-radius tube around the leading solution. -/
theorem exists_C1_perturbed_linear_branch (B : Z ≃L[ℝ] Z)
    {U : Set X} (hU : IsOpen U) {E : X×Z → Z} {z₀ : X → Z} {r K L ε : ℝ}
    (hr : 0<r) (hK : 0≤K) (hL : 0≤L) (hε : 0≤ε)
    (hB : ‖(B.symm : Z →L[ℝ] Z)‖≤L)
    (hsize : L*ε≤r/2) (hsmall : L*ε*(K+2)≤1/2)
    (hz : ∀ x∈U,ContDiffAt ℝ 1 z₀ x)
    (hDz : ∀ x∈U,‖fderiv ℝ z₀ x‖≤K)
    (hE : ∀ x∈U,∀ z : Z,‖z-z₀ x‖≤r → ContDiffAt ℝ 1 E (x,z))
    (hEv : ∀ x∈U,∀ z : Z,‖z-z₀ x‖≤r → ‖E (x,z)‖≤ε)
    (hED : ∀ x∈U,∀ z : Z,‖z-z₀ x‖≤r → ‖fderiv ℝ E (x,z)‖≤ε) :
    ∃ z : X → Z,ContDiffOn ℝ 1 z U ∧ ∀ x∈U,
      ContDiffAt ℝ 1 z x ∧ ‖z x-z₀ x‖≤L*ε ∧ ‖z x-z₀ x‖<r ∧
      B (z x-z₀ x)=E (x,z x) ∧
      ∀ y : Z,‖y-z₀ x‖≤r → B (y-z₀ x)=E (x,y) → y=z x := by
  have htr (x : X) (hx : x∈U) (w : Z) (hw : w∈closedBall (0:Z) r) :=
    translatedPerturbation_C1_bound B w hK hL hε hB (hz x hx) (hDz x hx)
      (hE x hx (z₀ x+w) (by simpa only [add_sub_cancel_left,mem_closedBall,dist_zero_right] using hw))
      (hEv x hx (z₀ x+w) (by simpa only [add_sub_cancel_left,mem_closedBall,dist_zero_right] using hw))
      (hED x hx (z₀ x+w) (by simpa only [add_sub_cancel_left,mem_closedBall,dist_zero_right] using hw))
  obtain ⟨w,hw⟩ := exists_C1_fixed_branch hU hr hsize hsmall
    (fun x hx z hz=>(htr x hx z hz).1)
    (fun x hx z hz=>(htr x hx z hz).2.1)
    (fun x hx z hz=>(htr x hx z hz).2.2)
  let z : X → Z := fun x=>z₀ x+w x
  have hzC (x : X) (hx : x∈U) : ContDiffAt ℝ 1 z x := (hz x hx).add (hw x hx).2.2.2.1
  refine ⟨z,fun x hx=>(hzC x hx).contDiffWithinAt,?_⟩
  intro x hx
  have hxw := hw x hx
  have hdist : z x-z₀ x=w x := by dsimp [z]; abel
  have heq : B (z x-z₀ x)=E (x,z x) := by
    have hh := congrArg B hxw.2.2.1
    change B (B.symm (E (x,z₀ x+w x)))=B (w x) at hh
    rw [B.apply_symm_apply] at hh
    rw [hdist]
    exact hh.symm
  refine ⟨hzC x hx,hdist ▸ hxw.1,?_,heq,?_⟩
  · rw [hdist]
    simpa only [mem_ball,dist_zero_right] using hxw.2.1
  · intro y hyr hye
    have hwy : translatedPerturbation B E z₀ (x,y-z₀ x)=y-z₀ x := by
      dsimp [translatedPerturbation]
      rw [add_sub_cancel,← hye,B.symm_apply_apply]
    have hyw := hxw.2.2.2.2 (y-z₀ x) (by simpa only [mem_closedBall,dist_zero_right] using hyr) hwy
    dsimp [z]
    rw [← hyw]
    abel

end PlanarMatching.Implicit
