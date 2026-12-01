import ProjectionGraphCompactTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

def euclideanGraphHomeomorph {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    EuclideanPlane ≃ₜ EuclideanPlane where
  toFun := euclideanGraphLift ψ
  invFun := euclideanGraphFlatten ψ
  left_inv := (euclideanGraphLift_inverse ψ).1
  right_inv := (euclideanGraphLift_inverse ψ).2
  continuous_toFun := (euclideanGraphLift_contDiff hψ).continuous
  continuous_invFun := by
    rw [euclideanGraphFlatten_eq_lift_neg]
    exact (euclideanGraphLift_contDiff hψ.neg).continuous

theorem euclideanGraphFlatten_contDiff {ψ : ℝ → ℝ} {n : ℕ∞ω}
    (hψ : ContDiff ℝ n ψ) : ContDiff ℝ n (euclideanGraphFlatten ψ) := by
  rw [euclideanGraphFlatten_eq_lift_neg]
  exact euclideanGraphLift_contDiff hψ.neg

theorem euclideanGraphFlatten_fderiv_partials {ψ : ℝ → ℝ} {φ : EuclideanPlane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ 1 φ) (x : EuclideanPlane) :
    fderiv ℝ (φ ∘ euclideanGraphFlatten ψ) (euclideanGraphLift ψ x) (EuclideanSpace.single 0 1) =
      fderiv ℝ φ x (EuclideanSpace.single 0 1)-
        deriv ψ (x 0)*fderiv ℝ φ x (EuclideanSpace.single 1 1) ∧
    fderiv ℝ (φ ∘ euclideanGraphFlatten ψ) (euclideanGraphLift ψ x) (EuclideanSpace.single 1 1) =
      fderiv ℝ φ x (EuclideanSpace.single 1 1) := by
  have hg : euclideanGraphLift (fun t => -ψ t) (euclideanGraphLift ψ x) = x := by
    rw [←euclideanGraphFlatten_eq_lift_neg]
    exact (euclideanGraphLift_inverse ψ).1 x
  have hh := euclideanGraphLift_fderiv_partials
    (hψ.neg.differentiable one_ne_zero ((euclideanGraphLift ψ x) 0))
    (hφ.differentiable one_ne_zero (euclideanGraphLift (fun t => -ψ t) (euclideanGraphLift ψ x)))
  rw [hg,←euclideanGraphFlatten_eq_lift_neg] at hh
  have hdneg : deriv (fun t => -ψ t) (x 0) = -deriv ψ (x 0) :=
    (hψ.differentiable one_ne_zero (x 0)).hasDerivAt.neg.deriv
  simpa only [(euclideanGraphLift_components ψ x).1,hdneg,neg_mul,sub_eq_add_neg] using hh

/-- The literal quadratic principal form associated with the graph's matrix
[[1,-a],[-a,1+a^2]]. -/
def euclideanGraphEnergy (a : ℝ) (v w : EuclideanPlane) : ℝ :=
  v 0*w 0-a*(v 1*w 0+v 0*w 1)+(1+a^2)*v 1*w 1

theorem euclideanGraphEnergy_eq_matrix (a : ℝ) (v w : EuclideanPlane) :
    euclideanGraphEnergy a v w =
      ∑ i : Fin 2, (∑ j : Fin 2, graphCoefficient a i j*v j)*w i := by
  simp only [euclideanGraphEnergy,Fin.sum_univ_two,graphCoefficient,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

theorem euclideanGraphEnergy_gradient_identity {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {φ : EuclideanPlane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (G : EuclideanPlane → EuclideanPlane) (x : EuclideanPlane) :
    euclideanGraphEnergy (deriv ψ (x 0)) (euclideanPullbackGradient ψ G x)
      (DeGiorgi.smoothGradField φ x) =
      ⟪G (euclideanGraphLift ψ x),DeGiorgi.smoothGradField
        (φ ∘ euclideanGraphFlatten ψ) (euclideanGraphLift ψ x)⟫_ℝ := by
  have hh := euclideanGraphFlatten_fderiv_partials hψ hφ x
  simp only [euclideanGraphEnergy,euclideanPullbackGradient_components,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,
    Pi.star_apply,star_trivial,DeGiorgi.smoothGradField,PiLp.toLp_apply,
    hh.1,hh.2]
  change (G (euclideanGraphLift ψ x) 0+deriv ψ (x 0)*G (euclideanGraphLift ψ x) 1)*
      (fderiv ℝ φ x (EuclideanSpace.single 0 1))-
    deriv ψ (x 0)*(G (euclideanGraphLift ψ x) 1*fderiv ℝ φ x (EuclideanSpace.single 0 1)+
      (G (euclideanGraphLift ψ x) 0+deriv ψ (x 0)*G (euclideanGraphLift ψ x) 1)*
        fderiv ℝ φ x (EuclideanSpace.single 1 1))+
    (1+(deriv ψ (x 0))^2)*G (euclideanGraphLift ψ x) 1*fderiv ℝ φ x (EuclideanSpace.single 1 1) = _
  ring

end RadialPower.ProjectionBoundaryGeometry
