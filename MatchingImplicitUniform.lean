import MatchingImplicitQuantitative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarMatching.Implicit
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- One explicit threshold and constant precede every matrix, residual and
configuration domain. Actual C1 errors of order A/p yield a constructed,
unique C1 branch with value and configuration-derivative errors of order C/p.
Only the matching parameters in the stated tube are claimed unique. -/
theorem uniform_C1_perturbed_linear_branch {r K L A : ℝ}
    (hr : 0<r) (hK : 0≤K) (hL : 0≤L) (hA : 0≤A) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p : ℝ,P≤p →
      ∀ B : Z ≃L[ℝ] Z,‖(B.symm : Z →L[ℝ] Z)‖≤L →
      ∀ U : Set X,IsOpen U → ∀ (z₀ : X → Z) (E : X×Z → Z),
      (∀ x∈U,ContDiffAt ℝ 1 z₀ x) → (∀ x∈U,‖fderiv ℝ z₀ x‖≤K) →
      (∀ x∈U,∀ z : Z,‖z-z₀ x‖≤r → ContDiffAt ℝ 1 E (x,z)) →
      (∀ x∈U,∀ z : Z,‖z-z₀ x‖≤r → ‖E (x,z)‖≤A/p) →
      (∀ x∈U,∀ z : Z,‖z-z₀ x‖≤r → ‖fderiv ℝ E (x,z)‖≤A/p) →
      ∃ z : X → Z,ContDiffOn ℝ 1 z U ∧ ∀ x∈U,
        ContDiffAt ℝ 1 z x ∧ ‖z x-z₀ x‖≤C/p ∧ ‖z x-z₀ x‖<r ∧
        B (z x-z₀ x)=E (x,z x) ∧
        ‖fderiv ℝ (fun y=>z y-z₀ y) x‖≤C/p ∧
        ∀ y : Z,‖y-z₀ x‖≤r → B (y-z₀ x)=E (x,y) → y=z x := by
  let P : ℝ := 1+2*L*A/r+2*L*A*(K+2)
  let C : ℝ := 1+L*A+2*L*A*(K+2)
  have hLA : 0≤L*A := mul_nonneg hL hA
  have hbig : 0≤2*L*A*(K+2) := by positivity
  have hfrac : 0≤2*L*A/r := by positivity
  have hP : 0<P := by dsimp [P]; linarith
  have hC : 0<C := by dsimp [C]; linarith
  refine ⟨P,C,hP,hC,?_⟩
  intro p hp B hB U hU z₀ E hz hDz hE hEv hED
  have hp0 : 0<p := hP.trans_le hp
  have hpr : 2*L*A/r≤p := by dsimp [P] at hp; linarith
  have hpD : 2*L*A*(K+2)≤p := by dsimp [P] at hp; linarith
  have hsize : L*(A/p)≤r/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp0]
    have hh := (div_le_iff₀ hr).mp hpr
    nlinarith
  have hsmall : L*(A/p)*(K+2)≤1/2 := by
    calc
      _ = (L*A*(K+2))/p := by ring
      _ ≤ 1/2 := (div_le_iff₀ hp0).mpr (by nlinarith)
  obtain ⟨z,hzOn,hzspec⟩ := exists_quantitative_C1_perturbed_branch B hU hr hK hL
    (div_nonneg hA hp0.le) hB hsize hsmall hz hDz hE hEv hED
  have hvalC : L*A≤C := by dsimp [C]; linarith
  have hderC : 2*L*A*(K+2)≤C := by dsimp [C]; linarith
  refine ⟨z,hzOn,?_⟩
  intro x hx
  obtain ⟨hzc,hzv,hzr,hze,hzd,hzu⟩ := hzspec x hx
  refine ⟨hzc,hzv.trans ?_,hzr,hze,hzd.trans ?_,hzu⟩
  · calc
      L*(A/p) = (L*A)/p := by ring
      _ ≤ C/p := div_le_div_of_nonneg_right hvalC hp0.le
  · calc
      2*(L*(A/p)*(K+2)) = (2*L*A*(K+2))/p := by ring
      _ ≤ C/p := div_le_div_of_nonneg_right hderC hp0.le

end PlanarMatching.Implicit
