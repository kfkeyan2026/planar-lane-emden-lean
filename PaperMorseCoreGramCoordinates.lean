import PaperMorseTranslationGramCount
import PaperMorseTranslationGram
import PaperMorseCoordinateInertia
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

def coreCoordinates {N:ℕ} (v:Fin N→E):Fin N×Fin 2→ℝ:=fun i=>v i.1 i.2

theorem bubbleTranslation_eq_translationMode (v:E):bubbleTranslation v=translationMode v:=rfl

/-- The whole-core Gram is a single strictly positive scalar multiple of
the ordinary scalar product in all 2N physical translation coordinates. -/
theorem translationCoreGram_eq_corePair {N:ℕ} (v w:Fin N→E):
    translationCoreGram v w=translationGramMass*
      MorseDirections.corePair (coreCoordinates v) (coreCoordinates w):=by
  unfold translationCoreGram
  simp_rw [bubbleTranslation_eq_translationMode,(scalar_translation_gram _ _).2]
  rw [←Finset.mul_sum]
  congr 1
  rw [MorseDirections.corePair,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,coreCoordinates,mul_comm]

theorem coreCoordinates_ne_zero {N:ℕ} {v:Fin N→E} (hv:v≠0):coreCoordinates v≠0:=by
  intro hz
  apply hv
  funext i
  ext j
  exact congrFun hz (i,j)

theorem corePair_zero_of_translationCoreGram_zero {N:ℕ} {v w:Fin N→E}
    (h:translationCoreGram v w=0):
    MorseDirections.corePair (coreCoordinates v) (coreCoordinates w)=0:=by
  rw [translationCoreGram_eq_corePair] at h
  exact (mul_eq_zero.mp h).resolve_left translationGramMass_pos.ne'

end PlanarArxiv.GroundStateEnergy
