import DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

namespace RadialPower.ProjectionBoundaryRegularity

private theorem smooth_test_partial_contDiff
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_cast)
  exact hF.clm_apply contDiff_const

private theorem smooth_test_partial_fderiv
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ
        (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip
        (EuclideanSpace.single i 1) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_cast)
  have h :=
    (hF.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)
  simpa using h.fderiv

theorem smooth_test_mixed_partials
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ
        (fun y => (fderiv ℝ φ y) (EuclideanSpace.single j 1)) x)
        (EuclideanSpace.single i 1) =
      (fderiv ℝ
        (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single j 1) := by
  rw [smooth_test_partial_fderiv hφ j x,
    smooth_test_partial_fderiv hφ i x]
  simpa using
    (hφ.contDiffAt.isSymmSndFDerivAt
      (by
        simp only [minSmoothness_of_isRCLikeNormedField]
        norm_cast))
      (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)

/--
Weak mixed partial derivatives commute under the stated weak derivative
identities. No additional integrability hypothesis is needed for this
definition: the proof only compares integrals and cancels real negations.
-/
theorem weak_mixed_partial_commute
    {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {i j : Fin d}
    {u ui uj gij : EuclideanSpace ℝ (Fin d) → ℝ}
    (hi : DeGiorgi.HasWeakPartialDeriv i ui u Ω)
    (hj : DeGiorgi.HasWeakPartialDeriv j uj u Ω)
    (hij : DeGiorgi.HasWeakPartialDeriv i gij uj Ω) :
    DeGiorgi.HasWeakPartialDeriv j gij ui Ω := by
  intro φ hφ hcφ hsφ
  let Diφ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)
  let Djφ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => (fderiv ℝ φ x) (EuclideanSpace.single j 1)

  have hDi : ContDiff ℝ (⊤ : ℕ∞) Diφ :=
    smooth_test_partial_contDiff hφ i
  have hDj : ContDiff ℝ (⊤ : ℕ∞) Djφ :=
    smooth_test_partial_contDiff hφ j

  have hcDi : HasCompactSupport Diφ :=
    hcφ.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hcDj : HasCompactSupport Djφ :=
    hcφ.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)

  have hsDi : tsupport Diφ ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ
      (EuclideanSpace.single i 1)).trans hsφ
  have hsDj : tsupport Djφ ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ
      (EuclideanSpace.single j 1)).trans hsφ

  have hi_test := hi Djφ hDj hcDj hsDj
  have hj_test := hj Diφ hDi hcDi hsDi

  have hclassical :
      (∫ x in Ω, u x *
        (fderiv ℝ Djφ x) (EuclideanSpace.single i 1)) =
      (∫ x in Ω, u x *
        (fderiv ℝ Diφ x) (EuclideanSpace.single j 1)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with x
    exact congrArg (fun t : ℝ => u x * t)
      (smooth_test_mixed_partials hφ i j x)

  have hfirst :
      (∫ x in Ω, ui x * Djφ x) =
      (∫ x in Ω, uj x * Diφ x) := by
    have hneg :
        -(∫ x in Ω, ui x * Djφ x) =
        -(∫ x in Ω, uj x * Diφ x) :=
      hi_test.symm.trans (hclassical.trans hj_test)
    exact neg_injective hneg

  change (∫ x in Ω, ui x * Djφ x) =
    -(∫ x in Ω, gij x * φ x)
  exact hfirst.trans (hij φ hφ hcφ hsφ)

end RadialPower.ProjectionBoundaryRegularity

#print axioms RadialPower.ProjectionBoundaryRegularity.smooth_test_mixed_partials
#print axioms RadialPower.ProjectionBoundaryRegularity.weak_mixed_partial_commute
