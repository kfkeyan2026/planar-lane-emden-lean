import LinearEntireTesting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- The same translation vector supplied by actual whole-plane
classification is zero under the literal manuscript weighted orthogonality. -/
theorem actual_entire_orthogonality_eliminates_translation {κ : ℝ} (hκ : 0 < κ)
    {f g : GramPlane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : ∃ M : ℝ, ∀x, |f x|≤M ∧ |g x|≤M)
    (c : ℝ) (v : GramPlane)
    (hrep : ∀x,
      f x=c*(2+fderiv ℝ (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).u ‖y‖) x x)+
        fderiv ℝ (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).u ‖y‖) x v ∧
      g x=c*(2+fderiv ℝ (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).v ‖y‖) x x)+
        fderiv ℝ (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).v ‖y‖) x v)
    (horth : ∀i:Fin 2, (∫x:GramPlane, entireTranslationTest i x*
      (translationCoefficientU κ*f x+translationCoefficientV κ*g x))=0) : v=0 := by
  let sol := globalSolution (massRatioParameter globalSolution κ)
  let cu := translationCoefficientU κ
  let cv := translationCoefficientV κ
  have hcu : 0 < cu := div_pos (Real.exp_pos _) hκ
  have hcv : 0 < cv := Real.exp_pos _
  obtain ⟨M,hM⟩ := hb
  have hbound (x:GramPlane) : |cu*f x+cv*g x| ≤ (cu+cv)*M := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hcu,abs_of_pos hcv]
    nlinarith [mul_le_mul_of_nonneg_left (hM x).1 hcu.le,
      mul_le_mul_of_nonneg_left (hM x).2 hcv.le]
  ext i
  let W : GramPlane → ℝ := fun x => entireTranslationTest i x*(cu*f x+cv*g x)
  let D : GramPlane → ℝ := fun x => entireTranslationTest i x*(c*(
    cu*(2+fderiv ℝ (fun y:GramPlane=>sol.u ‖y‖) x x)+
    cv*(2+fderiv ℝ (fun y:GramPlane=>sol.v ‖y‖) x x)))
  let T : GramPlane → ℝ := fun x => entireTranslationTest i x*(
    cu*fderiv ℝ (fun y:GramPlane=>sol.u ‖y‖) x v+
    cv*fderiv ℝ (fun y:GramPlane=>sol.v ‖y‖) x v)
  have hWi : Integrable W := entireTranslationTest_mul_integrable
    ((continuous_const.mul hf).add (continuous_const.mul hg)) hbound i
  obtain ⟨hTi,hTint⟩ := entire_translation_testing_formula sol hcu.le hcv.le v i
  change Integrable T at hTi
  have he (x:GramPlane) : W x=D x+T x := by
    dsimp only [W,D,T]
    rw [(hrep x).1,(hrep x).2]
    dsimp only [sol]
    ring
  have hDi : Integrable D := (hWi.sub hTi).congr (ae_of_all _ (fun x => by
    change W x-T x=D x
    rw [he]; ring))
  have hDe : (∫x:GramPlane,D x)=0 := entire_dilation_testing_zero sol cu cv c i
  have hWe : (∫x:GramPlane,W x)=0 := horth i
  have hTe : (∫x:GramPlane,T x)=0 := by
    simp_rw [he] at hWe
    rw [integral_add hDi hTi,hDe,zero_add] at hWe
    exact hWe
  have hv : v i*canonicalTranslationGram κ=0 := by
    change (∫x:GramPlane,T x)=v i*canonicalTranslationGram κ at hTint
    exact hTint.symm.trans hTe
  exact (mul_eq_zero.mp hv).resolve_right
    (ne_of_lt (canonicalTranslationGram_integrable_negative hκ).2)

/-- The original entire PDE and actual weighted orthogonality leave only
the genuine dilation. The representation and Gram nondegeneracy are proved. -/
theorem actual_orthogonal_entire_kernel_is_dilation {κ : ℝ} (hκ : 0 < κ)
    {f g : GramPlane → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀x, -Laplacian.laplacian f x =
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖x‖)*g x)
    (hPDEg : ∀x, -Laplacian.laplacian g x =
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖x‖)*f x)
    (hb : ∃ M : ℝ, ∀x, |f x|≤M ∧ |g x|≤M)
    (horth : ∀i:Fin 2, (∫x:GramPlane, entireTranslationTest i x*
      (translationCoefficientU κ*f x+translationCoefficientV κ*g x))=0) :
    ∃ c : ℝ, ∀x,
      f x=c*(2+fderiv ℝ (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).u ‖y‖) x x) ∧
      g x=c*(2+fderiv ℝ (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).v ‖y‖) x x) := by
  have hs := (massRatioParameter_spec globalSolution hκ).1
  obtain ⟨c,v,hrep⟩ := actual_plane_kernel_classification hs hf hg hPDEf hPDEg hb
  have hv := actual_entire_orthogonality_eliminates_translation hκ hf.continuous hg.continuous hb c v hrep horth
  subst v
  exact ⟨c,fun x => by simpa only [map_zero,add_zero] using hrep x⟩

end RadialPower.LinearInverse
