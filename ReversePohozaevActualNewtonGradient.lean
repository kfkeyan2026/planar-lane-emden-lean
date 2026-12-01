import ReversePohozaevLocalNewtonGradient
import ReversePohozaevPhysicalRenormalizedSplit
import ReversePohozaevTailDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open SignedGreen DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal renormalized Newton integral has its actual first derivative,
including integrability of the full inverse-vector kernel. -/
theorem planarRenormalizedPotential_hasFDerivAt {f : E → ℝ}
    (hf : Continuous f) (hi : Integrable f) (x : E) :
    Integrable (fun y : E => (f y*(‖x-y‖^2)⁻¹) • (x-y)) ∧
      HasFDerivAt (planarRenormalizedPotential f)
        (innerSL ℝ (-(2*Real.pi)⁻¹ •
          (∫ y : E, (f y*(‖x-y‖^2)⁻¹) • (x-y)))) x := by
  let R := ‖x‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : ‖x‖ < R := by dsimp [R]; linarith
  obtain ⟨hiL,hdL⟩ := local_newton_hasFDerivAt hf hi hR hx
  obtain ⟨hiT,hdT⟩ := physical_renormalized_tail_hasFDerivAt hf hi hR hx
  let J : E → E := fun y => (f y*(‖x-y‖^2)⁻¹) • (x-y)
  have hc : (closedBall (0:E) (2*R))ᶜ={y : E | 2*R < ‖y‖} := by
    ext y
    simp only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le,mem_ofPred_eq]
  have hiC : IntegrableOn J (closedBall (0:E) (2*R)) :=
    (integrableOn_congr_set_ae (planar_closedBall_ae_eq_ball (2*R))).mpr hiL
  have hiTc : IntegrableOn J (closedBall (0:E) (2*R))ᶜ := by rwa [hc]
  have hiJ : Integrable J := by
    rw [←integrableOn_univ,←union_compl_self (closedBall (0:E) (2*R))]
    exact integrableOn_union.mpr ⟨hiC,hiTc⟩
  have heJ : (∫ y,J y)=(∫ y in ball (0:E) (2*R),J y)+
      (∫ y in {y : E | 2*R < ‖y‖},J y) := by
    have h := (integral_add_compl (s := closedBall (0:E) (2*R))
      isClosed_closedBall.measurableSet hiJ).symm
    rw [setIntegral_congr_set (planar_closedBall_ae_eq_ball (2*R)),hc] at h
    exact h
  refine ⟨hiJ,?_⟩
  let a := (2*Real.pi)⁻¹*(∫ y in ball (0:E) (2*R),f y*Real.log (1+‖y‖))
  have hd := (hdL.add_const a).sub (hdT.const_mul (2*Real.pi)⁻¹)
  have heF : planarRenormalizedPotential f =
      fun z => newtonPotential ((ball (0:E) (2*R)).indicator f) z+a-
        (2*Real.pi)⁻¹*(∫ y in {y : E | 2*R < ‖y‖},
          f y*(Real.log ‖z-y‖-Real.log (1+‖y‖))) :=
    funext (planarRenormalizedPotential_eq_local_add_reference_sub_tail hf hi hR)
  rw [heF]
  convert! hd using 1
  rw [heJ]
  ext v
  simp only [J,map_add,map_smul,_root_.sub_apply,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  ring

/-- The gradient of the original nonradial Poisson solution is the actual
whole inverse-vector integral. Its integrability is part of the conclusion. -/
theorem actual_poisson_newton_hasFDerivAt {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀ x,0 ≤ f x) (hP : ∀ x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x => Real.exp (u x))) (x : E) :
    Integrable (fun y : E => (f y*(‖x-y‖^2)⁻¹) • (x-y)) ∧
      HasFDerivAt u (innerSL ℝ (-(2*Real.pi)⁻¹ •
        (∫ y : E,(f y*(‖x-y‖^2)⁻¹) • (x-y)))) x := by
  obtain ⟨c,hc⟩ := actual_poisson_constant_representation hu hf hi hn hP hei
  obtain ⟨hij,hd⟩ := planarRenormalizedPotential_hasFDerivAt hf hi x
  refine ⟨hij,?_⟩
  have he : u=fun z => c+planarRenormalizedPotential f z := funext hc
  rw [he]
  exact hd.const_add c

theorem actual_poisson_newton_gradient {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀ x,0 ≤ f x) (hP : ∀ x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x => Real.exp (u x))) (x : E) :
    DeGiorgi.smoothGradField u x = -(2*Real.pi)⁻¹ •
      (∫ y : E,(f y*(‖x-y‖^2)⁻¹) • (x-y)) := by
  have hd := (actual_poisson_newton_hasFDerivAt hu hf hi hn hP hei x).2.fderiv
  ext i
  change fderiv ℝ u x (EuclideanSpace.single i 1)=_
  rw [hd]
  simp only [innerSL_apply_apply,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,one_mul]

end RadialPower.ReversePohozaev
