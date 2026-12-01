import MatchingImplicitSmooth
import Mathlib.Analysis.Normed.Operator.Prod

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarMatching.Implicit
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def translatedPerturbation (B : Z ≃L[ℝ] Z) (E : X×Z → Z) (z₀ : X → Z) : X×Z → Z :=
  fun y=>B.symm (E (y.1,z₀ y.1+y.2))

/-- True derivative bounds for the actual moving-center coordinate map. -/
theorem shiftMap_C1_bound {z₀ : X → Z} {x : X} (w : Z) {K : ℝ}
    (hK : 0≤K) (hz : ContDiffAt ℝ 1 z₀ x) (hDz : ‖fderiv ℝ z₀ x‖≤K) :
    ContDiffAt ℝ 1 (fun y : X×Z=>(y.1,z₀ y.1+y.2)) (x,w) ∧
      ‖fderiv ℝ (fun y : X×Z=>(y.1,z₀ y.1+y.2)) (x,w)‖≤K+2 := by
  have hC : ContDiffAt ℝ 1 (fun y : X×Z=>(y.1,z₀ y.1+y.2)) (x,w) :=
    contDiffAt_fst.prodMk ((hz.comp (x,w) contDiffAt_fst).add contDiffAt_snd)
  let D : X×Z →L[ℝ] X×Z := (ContinuousLinearMap.fst ℝ X Z).prod
    ((fderiv ℝ z₀ x).comp (ContinuousLinearMap.fst ℝ X Z)+ContinuousLinearMap.snd ℝ X Z)
  have hD : HasFDerivAt (fun y : X×Z=>(y.1,z₀ y.1+y.2)) D (x,w) :=
    hasFDerivAt_fst.prodMk
      (((hz.differentiableAt (by norm_num)).hasFDerivAt.comp (x,w) hasFDerivAt_fst).add hasFDerivAt_snd)
  refine ⟨hC,?_⟩
  rw [hD.fderiv]
  have hcomp : ‖(fderiv ℝ z₀ x).comp (ContinuousLinearMap.fst ℝ X Z)‖≤K := by
    calc
      _ ≤ ‖fderiv ℝ z₀ x‖*‖ContinuousLinearMap.fst ℝ X Z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K*1 := mul_le_mul hDz (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _) hK
      _ = _ := mul_one _
  dsimp only [D]
  rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  apply max_le
  · exact (ContinuousLinearMap.norm_fst_le _ _ _).trans (by linarith)
  · exact (norm_add_le _ _).trans (by linarith [ContinuousLinearMap.norm_snd_le ℝ X Z])

/-- The linear inverse and moving leading term are composed with the actual
residual. Both quantitative bounds concern true function values/derivatives. -/
theorem translatedPerturbation_C1_bound (B : Z ≃L[ℝ] Z)
    {E : X×Z → Z} {z₀ : X → Z} {x : X} (w : Z) {K L ε : ℝ}
    (hK : 0≤K) (hL : 0≤L) (hε : 0≤ε)
    (hB : ‖(B.symm : Z →L[ℝ] Z)‖≤L)
    (hz : ContDiffAt ℝ 1 z₀ x) (hDz : ‖fderiv ℝ z₀ x‖≤K)
    (hE : ContDiffAt ℝ 1 E (x,z₀ x+w))
    (hEv : ‖E (x,z₀ x+w)‖≤ε) (hED : ‖fderiv ℝ E (x,z₀ x+w)‖≤ε) :
    ContDiffAt ℝ 1 (translatedPerturbation B E z₀) (x,w) ∧
      ‖translatedPerturbation B E z₀ (x,w)‖≤L*ε ∧
      ‖fderiv ℝ (translatedPerturbation B E z₀) (x,w)‖≤L*ε*(K+2) := by
  obtain ⟨hM,hMD⟩ := shiftMap_C1_bound w hK hz hDz
  let M : X×Z → X×Z := fun y=>(y.1,z₀ y.1+y.2)
  have hcomp : ContDiffAt ℝ 1 (translatedPerturbation B E z₀) (x,w) :=
    B.symm.contDiff.contDiffAt.comp (x,w) (hE.comp (x,w) hM)
  refine ⟨hcomp,?_,?_⟩
  · exact ((B.symm : Z →L[ℝ] Z).le_opNorm _).trans (mul_le_mul hB hEv (norm_nonneg _) hL)
  · have he : translatedPerturbation B E z₀=B.symm ∘ (E ∘ M) := rfl
    rw [he,fderiv_comp (x,w) B.symm.differentiableAt
      ((hE.differentiableAt (by norm_num)).comp (x,w) (hM.differentiableAt (by norm_num))),
      fderiv_comp (x,w) (f := M) (g := E)
        (hE.differentiableAt (by norm_num)) (hM.differentiableAt (by norm_num))]
    rw [B.symm.fderiv]
    calc
      _ ≤ ‖(B.symm : Z →L[ℝ] Z)‖*
          ‖(fderiv ℝ E (x,z₀ x+w)).comp (fderiv ℝ M (x,w))‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L*(ε*(K+2)) := mul_le_mul hB
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hED hMD (norm_nonneg _) hε))
        (norm_nonneg _) hL
      _ = _ := by ring

end PlanarMatching.Implicit
