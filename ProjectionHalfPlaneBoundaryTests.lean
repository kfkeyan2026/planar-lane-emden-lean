import ProjectionHalfPlaneCutoffConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem halfPlane_weak_test_of_cutoff_error {i : Fin 2} {f g ψ : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict UpperHalfPlane))
    (hg : LocallyIntegrable g (volume.restrict UpperHalfPlane))
    (hw : DeGiorgi.HasWeakPartialDeriv i g f UpperHalfPlane)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (he : Tendsto (fun n : ℕ => ∫ x in UpperHalfPlane,
      f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single i 1) * ψ x))
      atTop (𝓝 0)) :
    (∫ x in UpperHalfPlane, f x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -(∫ x in UpperHalfPlane, g x * ψ x) := by
  let Dψ : E → ℝ := fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)
  have hD : Continuous Dψ :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport Dψ := hcψ.fderiv_apply (𝕜 := ℝ) _
  have hfD : Integrable (fun x => f x * Dψ x) (volume.restrict UpperHalfPlane) :=
    hf.integrable_smul_right_of_hasCompactSupport hD hcD
  have hgψ : Integrable (fun x => g x * ψ x) (volume.restrict UpperHalfPlane) :=
    hg.integrable_smul_right_of_hasCompactSupport hψ.continuous hcψ
  have hmain := halfPlaneCutoff_integral_tendsto hfD
  have hright := halfPlaneCutoff_integral_tendsto hgψ
  have heq (n : ℕ) :
      (∫ x in UpperHalfPlane, halfPlaneCutoff n x * (f x * Dψ x)) +
      (∫ x in UpperHalfPlane,
        f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single i 1) * ψ x)) =
      -(∫ x in UpperHalfPlane, halfPlaneCutoff n x * (g x * ψ x)) := by
    have hcut := halfPlaneCutoff_contDiff n
    have hi₁ : Integrable (fun x => halfPlaneCutoff n x * (f x * Dψ x))
        (volume.restrict UpperHalfPlane) :=
      hfD.bdd_mul hcut.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (halfPlaneCutoff_mem_Icc n x).1]
          exact (halfPlaneCutoff_mem_Icc n x).2)
    have hdc : Continuous (fun x => fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single i 1)) :=
      (hcut.continuous_fderiv (by simp)).clm_apply continuous_const
    have hi₂ : Integrable (fun x => f x *
        (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single i 1) * ψ x))
        (volume.restrict UpperHalfPlane) :=
      hf.integrable_smul_right_of_hasCompactSupport (hdc.mul hψ.continuous) hcψ.mul_left
    have h := hw (fun x => halfPlaneCutoff n x * ψ x) (hcut.mul hψ)
      hcψ.mul_left (halfPlaneCutoff_test_support n ψ)
    rw [← integral_add hi₁ hi₂]
    calc
      _ = ∫ x in UpperHalfPlane, f x * fderiv ℝ (fun x => halfPlaneCutoff n x * ψ x) x
            (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change halfPlaneCutoff n x * (f x * Dψ x) +
            f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single i 1) * ψ x) =
            f x * fderiv ℝ (fun y => halfPlaneCutoff n y * ψ y) x (EuclideanSpace.single i 1)
          rw [fderiv_fun_mul (hcut.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
          simp only [add_apply,smul_apply,smul_eq_mul,Dψ]
          ring
      _ = _ := h.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => by ring)))
  have hl := hmain.add he
  have hrr := hright.neg
  have heqfun : (fun n : ℕ =>
      (∫ x in UpperHalfPlane, halfPlaneCutoff n x * (f x * Dψ x)) +
      (∫ x in UpperHalfPlane,
        f x * (fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single i 1) * ψ x))) =
      (fun n => -(∫ x in UpperHalfPlane, halfPlaneCutoff n x * (g x * ψ x))) := funext heq
  rw [heqfun] at hl
  simpa only [add_zero] using tendsto_nhds_unique hl hrr

theorem halfPlane_tangential_boundary_test {f g ψ : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict UpperHalfPlane))
    (hg : LocallyIntegrable g (volume.restrict UpperHalfPlane))
    (hw : DeGiorgi.HasWeakPartialDeriv 0 g f UpperHalfPlane)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x in UpperHalfPlane, f x * fderiv ℝ ψ x (EuclideanSpace.single 0 1)) =
      -(∫ x in UpperHalfPlane, g x * ψ x) := by
  apply halfPlane_weak_test_of_cutoff_error hf hg hw hψ hcψ
  simpa only [halfPlaneCutoff_tangent_deriv,zero_mul,mul_zero,integral_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem halfPlane_normal_boundary_test {f g ψ : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict UpperHalfPlane))
    (hg : LocallyIntegrable g (volume.restrict UpperHalfPlane))
    (hw : DeGiorgi.HasWeakPartialDeriv 1 g f UpperHalfPlane)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ UpperHalfPlane, |ψ x| ≤ C*x 1) :
    (∫ x in UpperHalfPlane, f x * fderiv ℝ ψ x (EuclideanSpace.single 1 1)) =
      -(∫ x in UpperHalfPlane, g x * ψ x) :=
  halfPlane_weak_test_of_cutoff_error hf hg hw hψ hcψ
    (halfPlaneCutoff_normal_error_tendsto hf hψ hcψ hC hbound)

end RadialPower.ProjectionBoundaryRegularity
