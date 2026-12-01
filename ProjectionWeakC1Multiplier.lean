import ProjectionWeakC1Tests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual weak product rule for a finite C1 multiplier. The test identity
is justified by genuine H01 approximation; smoothness of every order is not
an assumption. Algebra/integrability steps adapt the accepted mul_smooth proof. -/
theorem weakPartial_mul_C1 {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f η : E → ℝ}
    (hf : DeGiorgi.HasWeakPartialDeriv i g f Ω)
    (hη : ContDiff ℝ 1 η)
    (hf_L2 : MemLp f 2 (volume.restrict Ω))
    (hg_L2 : MemLp g 2 (volume.restrict Ω)) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => η x * g x + (fderiv ℝ η x) (EuclideanSpace.single i 1) * f x)
      (fun x => η x * f x) Ω := by
  have hf_int := hf_L2.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg_int := hg_L2.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro φ hφ_smooth hφ_supp hφ_sub
  have hηφ_smooth : ContDiff ℝ 1 (fun x => η x * φ x) := hη.mul (hφ_smooth.of_le (by simp))
  have hηφ_supp : HasCompactSupport (fun x => η x * φ x) := hφ_supp.mul_left
  have hηφ_tsub : tsupport (fun x => η x * φ x) ⊆ Ω :=
    (tsupport_smul_subset_right η φ).trans hφ_sub
  have hη_diff : Differentiable ℝ η := hη.differentiable (by simp)
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
  let ei : E := EuclideanSpace.single i (1 : ℝ)
  have fderiv_prod : ∀ x : E, (fderiv ℝ (fun y => η y * φ y) x) ei =
      η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei := by
    intro x
    rw [fderiv_fun_mul hη_diff.differentiableAt hφ_diff.differentiableAt]
    simp [add_apply, smul_apply, smul_eq_mul]
  have key :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simpa [fderiv_prod, ei] using weakPartial_integral_compactC1 hΩ hf_L2 hg_L2 hf hηφ_smooth hηφ_supp hηφ_tsub
  have hη_deriv_cont : Continuous (fun x => (fderiv ℝ η x) ei) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_deriv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
    (hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_deriv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
    hφ_supp.fderiv_apply (𝕜 := ℝ) ei
  have int_f_φ_dη :
      Integrable (fun x => f x * (φ x * (fderiv ℝ η x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (hφ_smooth.continuous.mul hη_deriv_cont) hφ_supp.smul_right
    simpa [smul_eq_mul] using h
  have int_f_η_dφ :
      Integrable (fun x => f x * (η x * (fderiv ℝ φ x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul hφ_deriv_cont) hφ_deriv_supp.mul_left
    simpa [smul_eq_mul] using h
  have int_g_ηφ : Integrable (fun x => g x * (η x * φ x)) (volume.restrict Ω) := by
    have h := hg_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul hφ_smooth.continuous) hηφ_supp
    simpa [smul_eq_mul] using h
  have key2 :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei) + f x * (φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simp_rw [← mul_add] at key ⊢
    exact key
  rw [integral_add int_f_η_dφ int_f_φ_dη] at key2
  change ∫ x in Ω, η x * f x * (fderiv ℝ φ x) ei =
    -∫ x in Ω, (η x * g x + (fderiv ℝ η x) ei * f x) * φ x
  have goal_rhs_conv :
      (fun x => (η x * g x + (fderiv ℝ η x) ei * f x) * φ x) =
        (fun x => g x * (η x * φ x) + f x * (φ x * (fderiv ℝ η x) ei)) := by
    ext x
    ring
  simp_rw [goal_rhs_conv]
  rw [integral_add int_g_ηφ int_f_φ_dη, neg_add]
  have goal_lhs_conv :
      (fun x => η x * f x * (fderiv ℝ φ x) ei) =
        (fun x => f x * (η x * (fderiv ℝ φ x) ei)) := by
    ext x
    ring
  simp_rw [goal_lhs_conv]
  linarith

theorem weakPartial_mul_C1_directionConstant {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f η : E → ℝ}
    (hf : DeGiorgi.HasWeakPartialDeriv i g f Ω)
    (hη : ContDiff ℝ 1 η)
    (hf_L2 : MemLp f 2 (volume.restrict Ω))
    (hg_L2 : MemLp g 2 (volume.restrict Ω))
    (hzero : ∀ x, (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => η x*g x) (fun x => η x*f x) Ω := by
  simpa only [hzero,zero_mul,add_zero] using weakPartial_mul_C1 hΩ hf hη hf_L2 hg_L2

/-- A C1 coefficient depending on another coordinate commutes with this
actual weak derivative. In particular, a graph coefficient chi'(x0) has no
normal derivative; no C-infinity coefficient hypothesis is introduced. -/
theorem weakPartial_mul_transverse_C1 {Ω : Set E} (hΩ : IsOpen Ω)
    {i j : Fin d} (hij : i ≠ j) {g f : E → ℝ} {η : ℝ → ℝ}
    (hf : DeGiorgi.HasWeakPartialDeriv i g f Ω) (hη : ContDiff ℝ 1 η)
    (hf_L2 : MemLp f 2 (volume.restrict Ω))
    (hg_L2 : MemLp g 2 (volume.restrict Ω)) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => η (x j)*g x) (fun x => η (x j)*f x) Ω := by
  have hc : ContDiff ℝ 1 (fun x : E => η (x j)) :=
    hη.comp (by fun_prop)
  apply weakPartial_mul_C1_directionConstant hΩ hf hc hf_L2 hg_L2
  intro x
  have hd := ((hη.differentiable one_ne_zero) (x j)).hasFDerivAt.comp x
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt
  have hd' : HasFDerivAt (fun y : E => η (y j))
      ((fderiv ℝ η (x j)).comp (EuclideanSpace.proj j : E →L[ℝ] ℝ)) x := by
    convert! hd using 1
  rw [hd'.fderiv]
  simp [Ne.symm hij]

end RadialPower.ProjectionBoundaryRegularity
