import PaperMorseDilationPairing
import PaperMorseWeightedOrthogonality
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set MeasureTheory
open scoped BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open RadialShooting RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

def bubbleTranslation (v x:E):ℝ:=fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v

theorem bubbleTranslation_continuous (v:E):Continuous (bubbleTranslation v):=by
  have he:bubbleTranslation v=(fun x=>(-4/(8+‖x‖^2))*inner ℝ x v):=
    funext (fun x=>scalar_bubble_derivative x v)
  rw [he]
  exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    (fun x=>by change (8+‖x‖^2:ℝ)≠0; positivity)).mul
      (continuous_id.inner continuous_const)

theorem bubbleTranslation_pair_integrable (v w:E):
    Integrable (fun x:E=>Real.exp (equalProfile ‖x‖)*bubbleTranslation v x*bubbleTranslation w x):=by
  apply (scalar_bubble_integrable_positive.1.mul_bdd
    (bubbleTranslation_continuous v).aestronglyMeasurable
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,bubbleTranslation] using scalar_bubble_derivative_bound x v))).mul_bdd
      (bubbleTranslation_continuous w).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,bubbleTranslation] using scalar_bubble_derivative_bound x w)

def translationCoreGram {N:ℕ} (v w:Fin N→E):ℝ:=
  ∑i,∫x:E,Real.exp (equalProfile ‖x‖)*bubbleTranslation (v i) x*bubbleTranslation (w i) x

theorem translationCoreGram_pos {N:ℕ} {v:Fin N→E} (hv:v≠0):0<translationCoreGram v v:=by
  have hi(i:Fin N):0≤∫x:E,Real.exp (equalProfile ‖x‖)*bubbleTranslation (v i) x*bubbleTranslation (v i) x:=
    integral_nonneg (fun x=>by
      change (0:ℝ)≤Real.exp (equalProfile ‖x‖)*bubbleTranslation (v i) x*bubbleTranslation (v i) x
      have hh:=mul_nonneg (Real.exp_pos (equalProfile ‖x‖)).le (sq_nonneg (bubbleTranslation (v i) x))
      nlinarith only [hh])
  have hex:∃i,v i≠0:=by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i,hi0⟩:=hex
  have hpos:0<∫x:E,Real.exp (equalProfile ‖x‖)*bubbleTranslation (v i) x*bubbleTranslation (v i) x:=by
    apply integral_pos_of_integrable_nonneg_nonzero
      ((((continuous_iff_continuousAt.mpr (fun r=>(equalProfile_derivative r).continuousAt)).comp
        continuous_norm).rexp.mul (bubbleTranslation_continuous (v i))).mul (bubbleTranslation_continuous (v i)))
      (bubbleTranslation_pair_integrable (v i) (v i))
      (fun x=>by
        change (0:ℝ)≤Real.exp (equalProfile ‖x‖)*bubbleTranslation (v i) x*bubbleTranslation (v i) x
        have hh:=mul_nonneg (Real.exp_pos (equalProfile ‖x‖)).le (sq_nonneg (bubbleTranslation (v i) x))
        nlinarith only [hh]) (x:=v i)
    change Real.exp (equalProfile ‖v i‖)*bubbleTranslation (v i) (v i)*bubbleTranslation (v i) (v i)≠0
    apply mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' ?_) ?_
    all_goals
      rw [bubbleTranslation,scalar_bubble_derivative,real_inner_self_eq_norm_sq]
      exact mul_ne_zero (div_ne_zero (by norm_num) (by positivity)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hi0))
  exact Finset.sum_pos' (fun j _=>hi j) ⟨i,Finset.mem_univ _,hpos⟩

theorem translationCoreGram_sum_left {N d:ℕ} (c:Fin d→ℝ) (v:Fin d→Fin N→E) (w:Fin N→E):
    translationCoreGram (∑j,c j • v j) w=∑j,c j*translationCoreGram (v j) w:=by
  classical
  unfold translationCoreGram
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he:(fun x:E=>Real.exp (equalProfile ‖x‖)*bubbleTranslation ((∑j,c j • v j) i) x*bubbleTranslation (w i) x)=
      fun x=>∑j,c j*(Real.exp (equalProfile ‖x‖)*bubbleTranslation (v j i) x*bubbleTranslation (w i) x):=by
    funext x
    simp only [bubbleTranslation,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,
      Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum _ (fun j _=>(bubbleTranslation_pair_integrable (v j i) (w i)).const_mul (c j))]
  simp only [integral_const_mul]

/-- Global weighted Gram orthogonality gives at most 2N translation modes;
no orthogonality at any individual core is assumed. -/
theorem translation_core_family_card_le {N d:ℕ} (v:Fin d→Fin N→E)
    (hv:∀j,v j≠0) (horth:∀i j,i≠j→translationCoreGram (v i) (v j)=0):d≤2*N:=by
  classical
  have hli:LinearIndependent ℝ v:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hsum i
    have hh:=translationCoreGram_sum_left c v (v i)
    rw [hsum] at hh
    have hz:translationCoreGram 0 (v i)=0:=by
      simp only [translationCoreGram,bubbleTranslation,Pi.zero_apply,map_zero,mul_zero,zero_mul,
        integral_zero,Finset.sum_const_zero]
    rw [hz] at hh
    have hs:(∑j,c j*translationCoreGram (v j) (v i))=c i*translationCoreGram (v i) (v i):=by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [horth j i hji,mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hs] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (translationCoreGram_pos (hv i)).ne'
  have hh:=hli.fintype_card_le_finrank
  simpa [Module.finrank_pi_fintype,finrank_euclideanSpace,mul_comm] using hh

end PlanarArxiv.GroundStateEnergy
