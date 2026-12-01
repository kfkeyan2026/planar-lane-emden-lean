import RadialMassAverageC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem RegularEquation.radial_hasFDerivAt_massAverage {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0) (x : E) :
    HasFDerivAt (fun y : E => w ‖y‖) (massAverage f ‖x‖ • innerSL ℝ x) x := by
  have hh := radial_hasFDerivAt h.derivative hd0 x
  convert! hh using 1
  by_cases hx : x=0
  · simp [hx,radialDerivative]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    unfold radialDerivative
    congr 1
    rw [massAverage_pos hr]
    have hf := h.flux hr.le
    apply (div_eq_div_iff (pow_ne_zero 2 hr.ne') hr.ne').mpr
    nlinarith

theorem RegularEquation.radial_contDiff_two {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0)
    {M : ℝ} (hf : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) :
    ContDiff ℝ 2 (fun x : E => w ‖x‖) := by
  have ha : ContDiff ℝ 1 (fun x : E => massAverage f ‖x‖) :=
    radial_contDiff_one (massAverageSlope_continuousOn h.continuous_source hf)
      (fun r hr => massAverage_hasDerivAt h.continuous_source hf hr)
      (by simp [massAverageSlope])
  exact contDiff_succ_iff_hasFDerivAt.mpr
    ⟨fun x => massAverage f ‖x‖ • innerSL ℝ x,
      ha.smul (innerSL ℝ).contDiff,h.radial_hasFDerivAt_massAverage hd0⟩

theorem RegularEquation.radial_hessian {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0)
    {M : ℝ} (hf : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => w ‖y‖)) x =
      (radialDerivative (massAverageSlope f) x).smulRight (innerSL ℝ x) +
      massAverage f ‖x‖ • ((innerSL ℝ (E:=E)).restrictScalars ℝ) := by
  have he : fderiv ℝ (fun y : E => w ‖y‖) =
      fun y => massAverage f ‖y‖ • innerSL ℝ y :=
    funext (fun y => (h.radial_hasFDerivAt_massAverage hd0 y).fderiv)
  rw [he]
  have ha := radial_hasFDerivAt (E:=E)
    (fun r hr => massAverage_hasDerivAt h.continuous_source hf hr)
    (show massAverageSlope f 0=0 by simp [massAverageSlope]) x
  have hh := (ha.smul (((innerSL ℝ (E:=E)).restrictScalars ℝ).hasFDerivAt)).fderiv
  convert! hh using 1
  ext u v
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  change (radialDerivative (massAverageSlope f) x) u*((innerSL ℝ x) v)+
    massAverage f ‖x‖*((innerSL ℝ u) v) =
    massAverage f ‖x‖*((innerSL ℝ u) v)+
    (radialDerivative (massAverageSlope f) x) u*((innerSL ℝ x) v)
  ring

theorem RegularEquation.radial_laplacian_zero {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0)
    {M : ℝ} (hf : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) :
    Laplacian.laplacian (fun x : RadialLaplacian.Plane => w ‖x‖) 0=f 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [h.radial_hessian hd0 hf]
  simp [radialDerivative,massAverage_zero]
  change f 0/2 * @inner ℝ RadialLaplacian.Plane _ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    f 0/2 * @inner ℝ RadialLaplacian.Plane _ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = f 0
  norm_num

theorem RegularEquation.profile_contDiffAt_pos {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0)
    {M : ℝ} (hf : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 w r := by
  let e : RadialLaplacian.Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hne : ‖e‖=1 := by simp [e]
  have hc := (h.radial_contDiff_two (E:=RadialLaplacian.Plane) hd0 hf).contDiffAt.comp r
    (contDiffAt_id.smul_const e)
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  change w t=w ‖t • e‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<t from ht),hne,mul_one]

theorem RegularEquation.radial_laplacian {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0)
    {M : ℝ} (hf : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) (x : RadialLaplacian.Plane) :
    Laplacian.laplacian (fun y : RadialLaplacian.Plane => w ‖y‖) x=f ‖x‖ := by
  by_cases hx : x=0
  · subst x
    simpa only [norm_zero] using h.radial_laplacian_zero hd0 hf
  · rw [RadialLaplacian.laplacian_radial hx
      (h.profile_contDiffAt_pos hd0 hf (norm_pos_iff.mpr hx))]
    exact h.classical_equation (norm_pos_iff.mpr hx)

end RadialShooting

#print axioms RadialShooting.RegularEquation.radial_hasFDerivAt_massAverage
#print axioms RadialShooting.RegularEquation.radial_contDiff_two
#print axioms RadialShooting.RegularEquation.radial_hessian
#print axioms RadialShooting.RegularEquation.radial_laplacian_zero
#print axioms RadialShooting.RegularEquation.profile_contDiffAt_pos
#print axioms RadialShooting.RegularEquation.radial_laplacian
