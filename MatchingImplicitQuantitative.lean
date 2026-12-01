import MatchingImplicitExistence
import MatchingImplicitDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarMatching.Implicit
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- The constructed branch differs from its moving leading term in both
actual value and actual configuration derivative by the residual size. -/
theorem exists_quantitative_C1_perturbed_branch (B : Z ≃L[ℝ] Z)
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
      ‖fderiv ℝ (fun y=>z y-z₀ y) x‖≤2*(L*ε*(K+2)) ∧
      ∀ y : Z,‖y-z₀ x‖≤r → B (y-z₀ x)=E (x,y) → y=z x := by
  obtain ⟨z,hzOn,hzspec⟩ := exists_C1_perturbed_linear_branch B hU hr hK hL hε hB
    hsize hsmall hz hDz hE hEv hED
  refine ⟨z,hzOn,?_⟩
  intro x hx
  obtain ⟨hzc,hzsize,hzr,hzeq,hunique⟩ := hzspec x hx
  let w : X → Z := fun y=>z y-z₀ y
  have hshift : z₀ x+w x=z x := by dsimp [w]; abel
  have ht := translatedPerturbation_C1_bound B (w x) hK hL hε hB (hz x hx) (hDz x hx)
    (by rw [hshift]; exact hE x hx (z x) hzr.le)
    (by rw [hshift]; exact hEv x hx (z x) hzr.le)
    (by rw [hshift]; exact hED x hx (z x) hzr.le)
  have hfix : ∀ᶠ y in 𝓝 x,translatedPerturbation B E z₀ (y,w y)=w y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    dsimp [translatedPerturbation,w]
    rw [add_sub_cancel,← (hzspec y hy).2.2.2.1,B.symm_apply_apply]
  have hw := implicit_derivative_small (translatedPerturbation B E z₀) w x (L*ε*(K+2))
    (ht.1.differentiableAt (by norm_num))
    ((hzc.differentiableAt (by norm_num)).sub ((hz x hx).differentiableAt (by norm_num)))
    hfix (by positivity) hsmall ht.2.2
  exact ⟨hzc,hzsize,hzr,hzeq,hw,hunique⟩

end PlanarMatching.Implicit
