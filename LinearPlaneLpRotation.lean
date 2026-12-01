import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear

local notation "P" => ℝ×ℝ
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)

/-- The literal real-coordinate rotation used for directional Hilbert transforms. -/
def planeRotation (θ:ℝ) (x:P) : P :=
  (Real.cos θ*x.1-Real.sin θ*x.2,Real.sin θ*x.1+Real.cos θ*x.2)

theorem planeRotation_complex (θ:ℝ) (x:P) :
    planeRotation θ x=Complex.measurableEquivRealProd
      (rotation (Circle.exp θ) (Complex.measurableEquivRealProd.symm x)) := by
  ext <;> simp [planeRotation,rotation_apply,Circle.coe_exp,Complex.exp_mul_I,
    Complex.cos_ofReal_re,Complex.sin_ofReal_re,add_comm]

theorem planeRotation_measurePreserving (θ:ℝ) : MeasurePreserving (planeRotation θ) μ μ := by
  have hh:=Complex.volume_preserving_equiv_real_prod.comp
    ((rotation (Circle.exp θ)).measurePreserving.comp
      Complex.volume_preserving_equiv_real_prod.symm)
  convert hh using 1
  · funext x
    exact planeRotation_complex θ x
  · exact (Measure.volume_eq_prod ℝ ℝ).symm
  · exact (Measure.volume_eq_prod ℝ ℝ).symm

theorem planeRotation_joint_continuous : Continuous (fun q:ℝ×P=>planeRotation q.1 q.2) := by
  unfold planeRotation
  fun_prop

def planeRotationContinuous (θ:ℝ) : C(P,P) :=
  ⟨planeRotation θ,planeRotation_joint_continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem planeRotationContinuous_continuous : Continuous planeRotationContinuous :=
  ContinuousMap.continuous_of_continuous_uncurry _ planeRotation_joint_continuous

theorem planeRotation_neg_apply (θ:ℝ) (x:P) :
    planeRotation (-θ) (planeRotation θ x)=x := by
  have h₁:=congrArg (fun s:ℝ=>s*x.1) (Real.sin_sq_add_cos_sq θ)
  have h₂:=congrArg (fun s:ℝ=>s*x.2) (Real.sin_sq_add_cos_sq θ)
  ext <;> dsimp [planeRotation] <;> simp only [Real.cos_neg,Real.sin_neg] <;> nlinarith

theorem planeRotation_apply_neg (θ:ℝ) (x:P) :
    planeRotation θ (planeRotation (-θ) x)=x := by
  simpa only [neg_neg] using planeRotation_neg_apply (-θ) x

variable (p:ℝ≥0∞) [Fact (1 ≤ p)]

/-- Actual pullback of Lp equivalence classes by a measure-preserving rotation. -/
def planeRotationLp (θ:ℝ) : Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (planeRotation θ) (planeRotation_measurePreserving θ)

theorem planeRotationLp_coeFn (θ:ℝ) (f:Lp ℝ p μ) :
    (planeRotationLp p θ f:P→ℝ)=ᵐ[μ]fun x=>f (planeRotation θ x) :=
  Lp.coeFn_compMeasurePreserving f (planeRotation_measurePreserving θ)

theorem planeRotationLp_norm (θ:ℝ) (f:Lp ℝ p μ) : ‖planeRotationLp p θ f‖=‖f‖ :=
  (planeRotationLp p θ).norm_map f

theorem planeRotationLp_neg_apply (θ:ℝ) (f:Lp ℝ p μ) :
    planeRotationLp p (-θ) (planeRotationLp p θ f)=f := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)=f
  rw [←Lp.compMeasurePreserving_comp_apply]
  have he:planeRotation θ ∘ planeRotation (-θ)=id:=funext (planeRotation_apply_neg θ)
  simp only [he,Lp.compMeasurePreserving_id_apply]

theorem planeRotationLp_apply_neg (θ:ℝ) (f:Lp ℝ p μ) :
    planeRotationLp p θ (planeRotationLp p (-θ) f)=f := by
  simpa only [neg_neg] using planeRotationLp_neg_apply p (-θ) f

def planeRotationLpEquiv (θ:ℝ) : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ where
  toLinearEquiv:=
    { (planeRotationLp p θ).toLinearMap with
      invFun:=planeRotationLp p (-θ)
      left_inv:=planeRotationLp_neg_apply p θ
      right_inv:=planeRotationLp_apply_neg p θ }
  norm_map':=planeRotationLp_norm p θ

/-- Strong joint continuity is proved for the actual Lp pullback, rather
than operator-norm continuity of translations or rotations. -/
theorem planeRotationLp_joint_continuous (hp:p≠⊤) :
    Continuous (fun q:ℝ×Lp ℝ p μ=>planeRotationLp p q.1 q.2) := by
  exact continuous_snd.compMeasurePreservingLp
    (planeRotationContinuous_continuous.comp continuous_fst)
    (fun q=>planeRotation_measurePreserving q.1) hp

theorem planeRotationLp_strong_continuous (hp:p≠⊤) (f:Lp ℝ p μ) :
    Continuous (fun θ=>planeRotationLp p θ f) := by
  exact (continuous_const:Continuous (fun _:ℝ=>f)).compMeasurePreservingLp
    planeRotationContinuous_continuous planeRotation_measurePreserving hp

end RadialPower.ProjectedLinear
