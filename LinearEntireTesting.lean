import LinearTranslationGramMatrix
import LinearTestingWeightIntegrals
import LinearPlaneKernelClassification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

def entireTranslationTest (i : Fin 2) (x : GramPlane) : ℝ :=
  Real.exp (equalProfile ‖x‖)*(x i/(8+‖x‖^2))

theorem entireTranslationTest_eq (i : Fin 2) :
    ProjectedLinear.translationTestingWeight (fun _=>1) 1 (0:GramPlane) i =
      entireTranslationTest i := by
  funext x
  simp [ProjectedLinear.translationTestingWeight,entireTranslationTest]

theorem entireTranslationTest_continuous (i : Fin 2) : Continuous (entireTranslationTest i) := by
  have h := ProjectedLinear.translationTestingWeight_continuous
    (continuous_const (y:=(1:ℝ))) 1 (0:GramPlane) i
  rwa [entireTranslationTest_eq] at h

theorem entireTranslationTest_integrable (i : Fin 2) : Integrable (entireTranslationTest i) := by
  have h := (ProjectedLinear.translationTestingWeight_integrable_bound
    (continuous_const (y:=(1:ℝ))) (B:=1) (fun _ => by norm_num)
    (by norm_num : (0:ℝ)<1) (0:GramPlane) i).1
  rwa [entireTranslationTest_eq] at h

theorem entireTranslationTest_mul_integrable {f : GramPlane → ℝ}
    (hf : Continuous f) {M : ℝ} (hb : ∀x,|f x|≤M) (i : Fin 2) :
    Integrable (fun x => entireTranslationTest i x*f x) := by
  exact (entireTranslationTest_integrable i).mul_bdd hf.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))

theorem actual_radial_dilation_even {s : ℝ} (sol : Solution s) (x : GramPlane) :
    fderiv ℝ (fun y : GramPlane => sol.u ‖y‖) (-x) (-x) =
      fderiv ℝ (fun y : GramPlane => sol.u ‖y‖) x x ∧
    fderiv ℝ (fun y : GramPlane => sol.v ‖y‖) (-x) (-x) =
      fderiv ℝ (fun y : GramPlane => sol.v ‖y‖) x x := by
  rw [(sol.equation_u.radial_hasFDerivAt_massAverage sol.initial_du (-x)).fderiv,
    (sol.equation_u.radial_hasFDerivAt_massAverage sol.initial_du x).fderiv,
    (sol.equation_v.radial_hasFDerivAt_massAverage sol.initial_dv (-x)).fderiv,
    (sol.equation_v.radial_hasFDerivAt_massAverage sol.initial_dv x).fderiv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq,norm_neg,and_self]

/-- True oddness under the volume-preserving plane negation annihilates
the dilation against each literal entire translation test. -/
theorem entire_dilation_testing_zero {s : ℝ} (sol : Solution s) (cu cv c : ℝ) (i : Fin 2) :
    (∫x:GramPlane, entireTranslationTest i x*(c*(
      cu*(2+fderiv ℝ (fun y:GramPlane=>sol.u ‖y‖) x x)+
      cv*(2+fderiv ℝ (fun y:GramPlane=>sol.v ‖y‖) x x))))=0 := by
  let F : GramPlane → ℝ := fun x => entireTranslationTest i x*(c*(
      cu*(2+fderiv ℝ (fun y:GramPlane=>sol.u ‖y‖) x x)+
      cv*(2+fderiv ℝ (fun y:GramPlane=>sol.v ‖y‖) x x)))
  have he := MeasureTheory.integral_comp (LinearIsometryEquiv.neg ℝ : GramPlane ≃ₗᵢ[ℝ] GramPlane) F
  have ho (x : GramPlane) : F (-x) = -F x := by
    dsimp only [F]
    rw [(actual_radial_dilation_even sol x).1,(actual_radial_dilation_even sol x).2]
    simp only [entireTranslationTest,norm_neg,PiLp.neg_apply,neg_div,mul_neg,neg_mul]
  change (∫x:GramPlane,F (-x))=∫x:GramPlane,F x at he
  simp_rw [ho] at he
  rw [integral_neg] at he
  change (∫x:GramPlane,F x)=0
  linarith

theorem entire_translation_testing_formula {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) (v : GramPlane) (i : Fin 2) :
    Integrable (fun x => entireTranslationTest i x*(
      cu*fderiv ℝ (fun y:GramPlane=>sol.u ‖y‖) x v+
      cv*fderiv ℝ (fun y:GramPlane=>sol.v ‖y‖) x v)) ∧
    (∫x:GramPlane, entireTranslationTest i x*(
      cu*fderiv ℝ (fun y:GramPlane=>sol.u ‖y‖) x v+
      cv*fderiv ℝ (fun y:GramPlane=>sol.v ‖y‖) x v)) =
      v i*(∫x:GramPlane,translationGramIntegrand sol cu cv
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) x) := by
  have hv : v=v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0+
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext j; fin_cases j <;> simp
  have he (x:GramPlane) : entireTranslationTest i x*(
      cu*fderiv ℝ (fun y:GramPlane=>sol.u ‖y‖) x v+
      cv*fderiv ℝ (fun y:GramPlane=>sol.v ‖y‖) x v) =
      v 0*translationGramEntryIntegrand sol cu cv i 0 x+
      v 1*translationGramEntryIntegrand sol cu cv i 1 x := by
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,smul_eq_mul,translationGramEntryIntegrand,entireTranslationTest]
    ring
  simp_rw [he]
  have h0 := (translationGramEntryIntegrand_integrable sol hcu hcv i 0).const_mul (v 0)
  have h1 := (translationGramEntryIntegrand_integrable sol hcu hcv i 1).const_mul (v 1)
  refine ⟨h0.add h1,?_⟩
  rw [integral_add h0 h1,integral_const_mul,integral_const_mul,
    translationGram_all_entries,translationGram_all_entries]
  fin_cases i <;> simp

end RadialPower.LinearInverse
