import PaperMorseBubbleLogMoment
import LinearEntireTesting
import LinearFiniteOrthogonalityLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open RadialShooting RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

def translationMode (v:E) (y:E):ℝ:=fderiv ℝ (fun x:E=>equalProfile ‖x‖) y v
def translationTestCoefficient :ℝ:=canonicalTranslationGram 1/(2*Real.exp (1/2))

theorem translationTestCoefficient_neg : translationTestCoefficient < 0:=
  div_neg_of_neg_of_pos (canonicalTranslationGram_integrable_negative zero_lt_one).2 (by positivity)

theorem scalar_translation_test_moment (v:E) (i:Fin 2):
    Integrable (fun x=>entireTranslationTest i x*translationMode v x) ∧
    (∫x:E,entireTranslationTest i x*translationMode v x)=translationTestCoefficient*v i:=by
  let b:=globalSolution (massRatioParameter globalSolution 1)
  let c:ℝ:=Real.exp (1/2)
  have hc:0<c:=Real.exp_pos _
  have hU:(fun y:E=>b.u ‖y‖)=fun y=>equalProfile ‖y‖:=by
    funext y
    dsimp only [b];rw [BoundedGap.actual_shape_at_one,(BoundedGap.actual_symmetric_profile (norm_nonneg y)).1]
  have hV:(fun y:E=>b.v ‖y‖)=fun y=>equalProfile ‖y‖:=by
    funext y
    dsimp only [b];rw [BoundedGap.actual_shape_at_one,(BoundedGap.actual_symmetric_profile (norm_nonneg y)).2]
  have hu:translationCoefficientU 1=c:=by norm_num [translationCoefficientU,c]
  have hv:translationCoefficientV 1=c:=by norm_num [translationCoefficientV,c]
  have ⟨hi,ht⟩:=entire_translation_testing_formula b hc.le hc.le v i
  rw [hU,hV] at hi ht
  have hc₂:2*c≠0:=by positivity
  have he (x:E):entireTranslationTest i x*(c*fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v+
      c*fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v)=(2*c)*(entireTranslationTest i x*translationMode v x):=by
    unfold translationMode;ring
  simp_rw [he] at hi ht
  have hbase:(∫x:E,translationGramIntegrand b c c (EuclideanSpace.basisFun (Fin 2) ℝ 0) x)=canonicalTranslationGram 1:=by
    rw [canonicalTranslationGram,hu,hv]
  rw [integral_const_mul,hbase] at ht
  refine ⟨(integrable_const_mul_iff hc₂.isUnit _).mp hi,?_⟩
  unfold translationTestCoefficient
  change _=canonicalTranslationGram 1/(2*c)*v i
  field_simp [hc.ne']
  linarith only [ht]

theorem physical_translation_test_limit {Ω:Set E} (hΩ:IsOpen Ω) {ρ:ℝ} (hρ:0<ρ)
    {δ:ℕ→ℝ} (hδ:∀n,0<δ n) (ht:Tendsto δ atTop (𝓝 0)) (ξ:ℕ→E)
    (hi:∀n,Metric.ball (ξ n) ρ⊆Ω) (e:ℕ→E→ℝ) (hc:∀n,ContinuousOn (e n) Ω)
    {M:ℝ} (hM:0≤M) (hb:∀n x,x∈Ω→|e n x|≤M) (v:E)
    (he:∀y,Tendsto (fun n=>e n (ξ n+δ n • y)) atTop (𝓝 (translationMode v y)))
    {χ:ℝ→ℝ} (hχ:Continuous χ) (hχ₀:χ 0=1) {B:ℝ} (hB:∀r,|χ r|≤B) (i:Fin 2):
    Tendsto (fun n=>∫x in Ω,translationTestingWeight χ (δ n) (ξ n) i x*e n x) atTop
      (𝓝 (translationTestCoefficient*v i)):=by
  simp_rw [original_translation_test_rescaling hΩ.measurableSet (hδ _) χ _ _ _]
  rw [←(scalar_translation_test_moment v i).2]
  exact weighted_blowup_integral_tendsto hΩ hρ hδ ht ξ hi hc hM hb he hχ hχ₀ hB (entireTranslationTest_integrable i)

end PlanarArxiv.GroundStateEnergy
