import ProjectionHalfPlaneBoundaryTests
import ProjectionReflectionIntegral
import ProjectionReflectionOddTest

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem reflection_comp_fderiv {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x v : E) :
    fderiv ℝ (φ ∘ normalReflection) x v = fderiv ℝ φ (normalReflection x) (normalReflection v) := by
  have h := ((hφ.differentiable (by simp)) (normalReflection x)).hasFDerivAt.comp x
    normalReflection.toContinuousLinearMap.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

theorem reflectionEvenTest_tangential_deriv {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : E) :
    fderiv ℝ (reflectionEvenTest φ) x (EuclideanSpace.single 0 1) =
      fderiv ℝ φ x (EuclideanSpace.single 0 1) +
      fderiv ℝ φ (normalReflection x) (EuclideanSpace.single 0 1) := by
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ normalReflection) :=
    hφ.comp normalReflection.toContinuousLinearMap.contDiff
  change fderiv ℝ (fun y => φ y+(φ ∘ normalReflection) y) x _ = _
  rw [fderiv_fun_add (hφ.differentiable (by simp) x) (hcomp.differentiable (by simp) x),
    add_apply,reflection_comp_fderiv hφ]
  congr 2
  ext i
  fin_cases i <;> simp

theorem reflectionOddTest_normal_deriv {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : E) :
    fderiv ℝ (reflectionOddTest φ) x (EuclideanSpace.single 1 1) =
      fderiv ℝ φ x (EuclideanSpace.single 1 1) +
      fderiv ℝ φ (normalReflection x) (EuclideanSpace.single 1 1) := by
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ normalReflection) :=
    hφ.comp normalReflection.toContinuousLinearMap.contDiff
  change fderiv ℝ (fun y => φ y-(φ ∘ normalReflection) y) x _ = _
  rw [fderiv_fun_sub (hφ.differentiable (by simp) x) (hcomp.differentiable (by simp) x),
    sub_apply,reflection_comp_fderiv hφ]
  have he : normalReflection (EuclideanSpace.single 1 1) = -(EuclideanSpace.single 1 1 : E) := by
    ext i
    fin_cases i <;> simp
  rw [he,map_neg,sub_neg_eq_add]

theorem evenExtension_weak_tangential {f g : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict UpperHalfPlane))
    (hg : LocallyIntegrable g (volume.restrict UpperHalfPlane))
    (hw : DeGiorgi.HasWeakPartialDeriv 0 g f UpperHalfPlane) :
    DeGiorgi.HasWeakPartialDeriv 0 (evenExtension g) (evenExtension f) univ := by
  intro φ hφ hcφ _hsφ
  simp only [Measure.restrict_univ]
  let Dφ : E → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single 0 1)
  have hD : Continuous Dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport Dφ := hcφ.fderiv_apply (𝕜 := ℝ) _
  have hD₁ := hf.integrable_smul_right_of_hasCompactSupport hD hcD
  have hD₂ := hf.integrable_smul_right_of_hasCompactSupport
    (hD.comp normalReflection.continuous) (reflection_comp_hasCompactSupport hcD)
  have hφ₁ := hg.integrable_smul_right_of_hasCompactSupport hφ.continuous hcφ
  have hφ₂ := hg.integrable_smul_right_of_hasCompactSupport
    (hφ.continuous.comp normalReflection.continuous) (reflection_comp_hasCompactSupport hcφ)
  calc
    _ = ∫ x in UpperHalfPlane, f x*(Dφ x+Dφ (normalReflection x)) := evenExtension_integral_mul hD₁ hD₂
    _ = ∫ x in UpperHalfPlane, f x*fderiv ℝ (reflectionEvenTest φ) x (EuclideanSpace.single 0 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        congrArg (fun z => f x*z) (reflectionEvenTest_tangential_deriv hφ x).symm
    _ = -(∫ x in UpperHalfPlane, g x*reflectionEvenTest φ x) :=
      halfPlane_tangential_boundary_test hf hg hw (reflectionEvenTest_contDiff hφ)
        (reflectionEvenTest_hasCompactSupport hcφ)
    _ = _ := (congrArg Neg.neg (evenExtension_integral_mul hφ₁ hφ₂)).symm

theorem evenExtension_weak_normal {f g : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict UpperHalfPlane))
    (hg : LocallyIntegrable g (volume.restrict UpperHalfPlane))
    (hw : DeGiorgi.HasWeakPartialDeriv 1 g f UpperHalfPlane) :
    DeGiorgi.HasWeakPartialDeriv 1 (oddExtension g) (evenExtension f) univ := by
  intro φ hφ hcφ _hsφ
  simp only [Measure.restrict_univ]
  let Dφ : E → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single 1 1)
  have hD : Continuous Dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport Dφ := hcφ.fderiv_apply (𝕜 := ℝ) _
  have hD₁ := hf.integrable_smul_right_of_hasCompactSupport hD hcD
  have hD₂ := hf.integrable_smul_right_of_hasCompactSupport
    (hD.comp normalReflection.continuous) (reflection_comp_hasCompactSupport hcD)
  have hφ₁ := hg.integrable_smul_right_of_hasCompactSupport hφ.continuous hcφ
  have hφ₂ := hg.integrable_smul_right_of_hasCompactSupport
    (hφ.continuous.comp normalReflection.continuous) (reflection_comp_hasCompactSupport hcφ)
  obtain ⟨C,hC,hbound⟩ := reflectionOddTest_linear_bound hφ hcφ
  have hb (x : E) (hx : x ∈ UpperHalfPlane) : |reflectionOddTest φ x| ≤ C*x 1 := by
    simpa only [abs_of_pos (show 0 < x 1 from hx)] using hbound x
  calc
    _ = ∫ x in UpperHalfPlane, f x*(Dφ x+Dφ (normalReflection x)) := evenExtension_integral_mul hD₁ hD₂
    _ = ∫ x in UpperHalfPlane, f x*fderiv ℝ (reflectionOddTest φ) x (EuclideanSpace.single 1 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        congrArg (fun z => f x*z) (reflectionOddTest_normal_deriv hφ x).symm
    _ = -(∫ x in UpperHalfPlane, g x*reflectionOddTest φ x) :=
      halfPlane_normal_boundary_test hf hg hw (reflectionOddTest_contDiff hφ)
        (reflectionOddTest_hasCompactSupport hcφ) hC hb
    _ = _ := (congrArg Neg.neg (oddExtension_integral_mul hφ₁ hφ₂)).symm

end RadialPower.ProjectionBoundaryRegularity
