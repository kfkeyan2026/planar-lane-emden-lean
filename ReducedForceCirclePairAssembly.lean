import ReducedMovingScalarGradientPair
import ReducedC1ForceConfiguration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology BigOperators
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

def forcePairRepack : ((ℝ×E)×(ℝ×E)) →L[ℝ] ForceCircleJet :=
  let U := ContinuousLinearMap.fst ℝ (ℝ×E) (ℝ×E)
  let V := ContinuousLinearMap.snd ℝ (ℝ×E) (ℝ×E)
  let a := ContinuousLinearMap.fst ℝ ℝ E
  let b := ContinuousLinearMap.snd ℝ ℝ E
  ((a.comp U).prod (a.comp V)).prod ((b.comp U).prod (b.comp V))

theorem forcePairRepack_norm (a b:ℝ×E) :
    ‖forcePairRepack (a,b)‖=max ‖a‖ ‖b‖ := by
  change max (max ‖a.1‖ ‖b.1‖) (max ‖a.2‖ ‖b.2‖)=
    max (max ‖a.1‖ ‖a.2‖) (max ‖b.1‖ ‖b.2‖)
  exact max_max_max_comm _ _ _ _

theorem forcePairRepack_curve_bound (U V:ℝ→ℝ×E)
    (hU:HasDerivAt U (deriv U 0) 0) (hV:HasDerivAt V (deriv V 0) 0)
    {B:ℝ} (hb:(‖U 0‖+‖deriv U 0‖)+(‖V 0‖+‖deriv V 0‖)≤B) :
    let F:=fun t=>forcePairRepack (U t,V t)
    HasDerivAt F (deriv F 0) 0 ∧ ‖F 0‖+‖deriv F 0‖≤B := by
  dsimp only
  have hd:=forcePairRepack.hasFDerivAt.comp_hasDerivAt 0 (hU.prodMk hV)
  change HasDerivAt (fun t=>forcePairRepack (U t,V t))
    (forcePairRepack (deriv U 0,deriv V 0)) 0 at hd
  refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
  rw [hd.deriv,forcePairRepack_norm,forcePairRepack_norm]
  have h0:max ‖U 0‖ ‖V 0‖≤‖U 0‖+‖V 0‖:=max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h1:max ‖deriv U 0‖ ‖deriv V 0‖≤‖deriv U 0‖+‖deriv V 0‖:=max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  linarith

theorem scalar_gradient_pair_sum {ι:Type*} [Fintype ι]
    (f:ι→E→ℝ) (x:E) (hf:∀j,DifferentiableAt ℝ (f j) x) :
    (∑j,(f j x,DeGiorgi.smoothGradField (f j) x))=
      ((∑j,f j x),DeGiorgi.smoothGradField (fun y=>∑j,f j y) x) := by
  apply Prod.ext
  · simp only [Prod.fst_sum]
  · simp only [Prod.snd_sum,smoothGradField_eq_gradient,gradient]
    rw [fderiv_fun_sum (fun j _=>hf j),map_sum]

theorem scalar_gradient_pair_const_mul (f:E→ℝ) (x:E) (a:ℝ)
    (hf:DifferentiableAt ℝ f x) :
    a • (f x,DeGiorgi.smoothGradField f x)=
      (a*f x,DeGiorgi.smoothGradField (fun y=>a*f y) x) := by
  apply Prod.ext
  · rfl
  · simp only [Prod.smul_snd,smoothGradField_eq_gradient,gradient]
    rw [fderiv_const_mul hf a,map_smul]

/-- The sum of actual individual jets is exactly the jet of the sum.
The leading field is scaled before taking its spatial gradient. -/
theorem normalized_force_pair_sum_identity {ι:Type*} [Fintype ι]
    (U V G:ι→E→ℝ) (x:E) (p a b:ℝ)
    (hU:∀j,DifferentiableAt ℝ (U j) x)
    (hV:∀j,DifferentiableAt ℝ (V j) x)
    (hG:∀j,DifferentiableAt ℝ (G j) x) :
    forcePairRepack
      (p • (∑j,(U j x,DeGiorgi.smoothGradField (U j) x))-
        a • (∑j,(G j x,DeGiorgi.smoothGradField (G j) x)),
       p • (∑j,(V j x,DeGiorgi.smoothGradField (V j) x))-
        b • (∑j,(G j x,DeGiorgi.smoothGradField (G j) x))) =
    p • (((∑j,U j x),(∑j,V j x)),
       (DeGiorgi.smoothGradField (fun y=>∑j,U j y) x,
        DeGiorgi.smoothGradField (fun y=>∑j,V j y) x))-
      ((a*(∑j,G j x),b*(∑j,G j x)),
       (DeGiorgi.smoothGradField (fun y=>a*(∑j,G j y)) x,
        DeGiorgi.smoothGradField (fun y=>b*(∑j,G j y)) x)) := by
  rw [scalar_gradient_pair_sum U x hU,scalar_gradient_pair_sum V x hV,
    scalar_gradient_pair_sum G x hG]
  have hGS:DifferentiableAt ℝ (fun y=>∑j,G j y) x:=DifferentiableAt.fun_sum (fun j _=>hG j)
  rw [scalar_gradient_pair_const_mul _ x a hGS,scalar_gradient_pair_const_mul _ x b hGS]
  rfl

end RadialPower.ReducedEquations
