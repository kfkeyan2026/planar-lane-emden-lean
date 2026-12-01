import PaperMorseTranslationMoments

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open RadialShooting RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

def translationGramMass:ℝ:= -4*translationTestCoefficient

theorem translationGramMass_pos : 0<translationGramMass:=
  mul_pos_of_neg_of_neg (by norm_num) translationTestCoefficient_neg

/-- The same normalization is used in the localized multiplier moments
and the global weighted scalar product of translation modes. -/
theorem scalar_translation_gram (v w:E):
    Integrable (fun y:E=>Real.exp (equalProfile ‖y‖)*translationMode v y*translationMode w y) ∧
    (∫y:E,Real.exp (equalProfile ‖y‖)*translationMode v y*translationMode w y)=
      translationGramMass*inner ℝ v w:=by
  have hE (y:E):Real.exp (equalProfile ‖y‖)*translationMode v y*translationMode w y=
      (-4)*∑i:Fin 2,w i*(entireTranslationTest i y*translationMode v y):=by
    rw [show translationMode w y=(-4/(8+‖y‖^2))*inner ℝ y w from scalar_bubble_derivative y w]
    simp only [entireTranslationTest,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fin.sum_univ_two]
    ring
  have hi (i:Fin 2):Integrable (fun y:E=>w i*(entireTranslationTest i y*translationMode v y)):=
    (scalar_translation_test_moment v i).1.const_mul _
  have hsum:Integrable (fun y:E=>∑i:Fin 2,w i*(entireTranslationTest i y*translationMode v y)):=
    integrable_finsetSum _ (fun i _=>hi i)
  simp_rw [hE]
  refine ⟨hsum.const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>hi i)]
  simp only [integral_const_mul,(scalar_translation_test_moment v _).2,translationGramMass,
    PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fin.sum_univ_two]
  ring

end PlanarArxiv.GroundStateEnergy
