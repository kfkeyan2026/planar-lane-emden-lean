import ProjectionHalfPlaneReflectionGeometry
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace NNReal

noncomputable section

namespace RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

def reflectionOddTest (φ : E → ℝ) (x : E) : ℝ :=
  φ x - φ (normalReflection x)

def reflectionEvenTest (φ : E → ℝ) (x : E) : ℝ :=
  φ x + φ (normalReflection x)

theorem reflectionOddTest_contDiff
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (reflectionOddTest φ) := by
  exact hφ.sub
    (hφ.comp normalReflection.toContinuousLinearMap.contDiff)

theorem reflectionEvenTest_contDiff
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (reflectionEvenTest φ) := by
  exact hφ.add
    (hφ.comp normalReflection.toContinuousLinearMap.contDiff)

theorem reflection_comp_hasCompactSupport
    {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ normalReflection) := by
  have hK : IsCompact (normalReflection '' tsupport φ) :=
    hφ.image normalReflection.continuous
  have hs :
      Function.support (φ ∘ normalReflection) ⊆
        normalReflection '' tsupport φ := by
    intro x hx
    have hr : normalReflection x ∈ tsupport φ := by
      apply subset_closure
      exact hx
    refine ⟨normalReflection x, hr, ?_⟩
    change normalReflectionFun (normalReflectionFun x) = x
    exact normalReflectionFun_involutive x
  have ht :
      tsupport (φ ∘ normalReflection) ⊆
        normalReflection '' tsupport φ :=
    closure_minimal hs hK.isClosed
  exact hK.of_isClosed_subset isClosed_closure ht

theorem reflectionOddTest_hasCompactSupport
    {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (reflectionOddTest φ) := by
  exact hφ.sub (reflection_comp_hasCompactSupport hφ)

theorem reflectionEvenTest_hasCompactSupport
    {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (reflectionEvenTest φ) := by
  exact hφ.add (reflection_comp_hasCompactSupport hφ)

theorem normalReflection_eq_self_of_one_eq_zero
    {x : E} (hx : x 1 = 0) :
    normalReflection x = x := by
  ext i
  fin_cases i <;> simp [hx]

theorem reflectionOddTest_eq_zero_of_one_eq_zero
    (φ : E → ℝ) {x : E} (hx : x 1 = 0) :
    reflectionOddTest φ x = 0 := by
  simp [reflectionOddTest, normalReflection_eq_self_of_one_eq_zero hx]

theorem sub_normalReflection_eq_smul_single (x : E) :
    x - normalReflection x =
      (2 * x 1) • (EuclideanSpace.single 1 1 : E) := by
  ext i
  fin_cases i
  · simp
  · simp
    ring

theorem norm_sub_normalReflection (x : E) :
    ‖x - normalReflection x‖ = 2 * |x 1| := by
  rw [sub_normalReflection_eq_smul_single, norm_smul]
  have he : ‖(EuclideanSpace.single 1 1 : E)‖ = 1 := by
    simp
  rw [he, mul_one, Real.norm_eq_abs, abs_mul]
  norm_num

theorem compactlySupported_contDiff_fderiv_bound
    {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖fderiv ℝ φ x‖ ≤ M := by
  have hd : Continuous (fderiv ℝ φ) :=
    hφ.continuous_fderiv (by simp)
  have hcompact :
      IsCompact ((fun x : E => ‖fderiv ℝ φ x‖) '' tsupport φ) :=
    hc.image hd.norm
  obtain ⟨B, hB⟩ := hcompact.bddAbove
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · have hzero : φ =ᶠ[𝓝 x] (fun _ : E => (0 : ℝ)) := by
      have hn : (tsupport φ)ᶜ ∈ 𝓝 x :=
        isClosed_closure.isOpen_compl.mem_nhds hx
      filter_upwards [hn] with y hy
      by_contra hne
      exact hy (subset_closure (show y ∈ Function.support φ from hne))
    have hderiv : fderiv ℝ φ x = 0 := by
      rw [hzero.fderiv_eq]
      simp
    rw [hderiv, norm_zero]
    exact le_max_right _ _

theorem reflectionOddTest_linear_bound
    {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : E, |reflectionOddTest φ x| ≤ C * |x 1| := by
  obtain ⟨M, hM, hbound⟩ :=
    compactlySupported_contDiff_fderiv_bound hφ hc
  let K : ℝ≥0 := ⟨M, hM⟩
  have hdiff : Differentiable ℝ φ :=
    hφ.differentiable (by simp)
  have hnn : ∀ x : E, ‖fderiv ℝ φ x‖₊ ≤ K := by
    intro x
    exact_mod_cast hbound x
  have hLip : LipschitzWith K φ :=
    lipschitzWith_of_nnnorm_fderiv_le hdiff hnn
  refine ⟨2 * M, mul_nonneg (by norm_num) hM, ?_⟩
  intro x
  have hdist := hLip.dist_le_mul x (normalReflection x)
  have hest :
      |φ x - φ (normalReflection x)| ≤
        M * ‖x - normalReflection x‖ := by
    have hh : dist (φ x) (φ (normalReflection x)) ≤ M * dist x (normalReflection x) := hdist
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hh
  calc
    |reflectionOddTest φ x|
        = |φ x - φ (normalReflection x)| := rfl
    _ ≤ M * ‖x - normalReflection x‖ := hest
    _ = (2 * M) * |x 1| := by
      rw [norm_sub_normalReflection]
      ring

#print axioms reflectionOddTest_contDiff
#print axioms reflectionEvenTest_contDiff
#print axioms reflection_comp_hasCompactSupport
#print axioms reflectionOddTest_hasCompactSupport
#print axioms reflectionEvenTest_hasCompactSupport
#print axioms normalReflection_eq_self_of_one_eq_zero
#print axioms reflectionOddTest_eq_zero_of_one_eq_zero
#print axioms sub_normalReflection_eq_smul_single
#print axioms norm_sub_normalReflection
#print axioms compactlySupported_contDiff_fderiv_bound
#print axioms reflectionOddTest_linear_bound

end RadialPower.ProjectionBoundaryRegularity
