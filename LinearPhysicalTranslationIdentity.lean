import LinearFiniteGramVariableCoefficients
import ProjectionAmplitudes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower.LinearInverse

def physicalRadialComponent (A q δ : ℝ) (ξ : GramPlane) (w : ℝ → ℝ) (x : GramPlane) : ℝ :=
  (A/q)*(q+w (δ⁻¹*‖x-ξ‖))

/-- Actual spatial differentiation of the literal physical component,
including its centre, under the manuscript inner-coordinate scaling. -/
theorem physical_translation_identity {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0 = 0)
    (p A q : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ y e : GramPlane) :
    p*δ * fderiv ℝ (physicalRadialComponent A q δ ξ w) (ξ+δ • y) e =
      (p*A/q) * fderiv ℝ (fun z : GramPlane => w ‖z‖) y e := by
  let T : GramPlane → GramPlane := fun x => δ⁻¹ • (x-ξ)
  have hT : HasFDerivAt T (δ⁻¹ • ContinuousLinearMap.id ℝ GramPlane) (ξ+δ • y) :=
    ((hasFDerivAt_id (ξ+δ • y)).sub_const ξ).const_smul δ⁻¹
  have hTy : T (ξ+δ • y) = y := by
    dsimp [T]
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  have hw := radial_hasFDerivAt eqn.derivative hd0 y
  have hw' : HasFDerivAt (fun z : GramPlane => w ‖z‖) (radialDerivative dw y) (T (ξ+δ • y)) := by
    simpa only [hTy] using hw
  have hwT := hw'.comp (ξ+δ • y) hT
  have hd := (hwT.const_add q).const_mul (A/q)
  simp only [Function.comp_def] at hd
  have heq : (fun x : GramPlane => (A/q)*(q+w ‖T x‖)) = physicalRadialComponent A q δ ξ w := by
    funext x
    simp only [T,physicalRadialComponent,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
  rw [heq] at hd
  rw [hd.fderiv,hw.fderiv]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul]
  field_simp [hδ.ne']

theorem actual_physical_translation_pair {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (hp : 0 < p) (hκ : 0 < κ) (L : ℝ) (ξ y : GramPlane) (j : Fin 2) :
    let A := ProjectionCell.amplitudeU p (κ*p) L
    let B := ProjectionCell.amplitudeV p (κ*p) L
    let δ := Real.exp (-L)
    p*δ * fderiv ℝ (physicalRadialComponent A (κ*p) δ ξ a.u)
      (ξ+δ • y) (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        (A/κ)*fderiv ℝ (fun x : GramPlane => a.u ‖x‖) y (EuclideanSpace.basisFun (Fin 2) ℝ j) ∧
    p*δ * fderiv ℝ (physicalRadialComponent B p δ ξ a.v)
      (ξ+δ • y) (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        B*fderiv ℝ (fun x : GramPlane => a.v ‖x‖) y (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  dsimp only
  constructor
  · rw [physical_translation_identity a.equation_u a.initial_du p _ _ (Real.exp_pos _) ξ y]
    congr 1
    field_simp [hp.ne',hκ.ne']
  · rw [physical_translation_identity a.equation_v a.initial_dv p _ _ (Real.exp_pos _) ξ y]
    congr 1
    exact mul_div_cancel_left₀ _ hp.ne'

end RadialPower.LinearInverse
