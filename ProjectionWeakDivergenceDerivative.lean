import ProjectionWeakMixedDerivative
import ProjectionNormalFluxRecovery
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A coordinate partial of a smooth compact test is again a smooth
compact test, with support contained in the original test's support. -/
theorem divergence_test_partial_properties
    {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ)
    (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ∧
      HasCompactSupport
        (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ∧
      tsupport
        (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ⊆
        tsupport φ := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_cast)
  exact ⟨hF.clm_apply contDiff_const,
    hcφ.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1),
    tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)⟩

/-- Multiplying an actual L² field by a smooth compact test gives an
integrable product on an arbitrary restricted domain. -/
theorem divergence_test_product_integrable
    {Ω : Set E}
    {f ψ : E → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => f x * ψ x) (volume.restrict Ω) := by
  have hψLp : MemLp ψ 2 (volume.restrict Ω) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict Ω
  exact real_mul_integrable_L2 hf hψLp

/-- Differentiating the scalar divergence equation in coordinate `i`
gives the scalar divergence equation for the actual weak derivatives.

All fields have actual L² membership. The products appearing in the
original, intermediate, and differentiated test identities are integrable.
No openness assumption on the test domain is required. -/
theorem projection_weak_divergence_derivative
    {Ω : Set E}
    {i : Fin d}
    {flux dflux : Fin d → E → ℝ}
    {g dg : E → ℝ}
    (hflux : ∀ j, MemLp (flux j) 2 (volume.restrict Ω))
    (hdflux : ∀ j, MemLp (dflux j) 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hdg : MemLp dg 2 (volume.restrict Ω))
    (hweakFlux : ∀ j,
      DeGiorgi.HasWeakPartialDeriv i (dflux j) (flux j) Ω)
    (hweakG : DeGiorgi.HasWeakPartialDeriv i dg g Ω)
    (heq : ∀ φ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∑ j : Fin d,
        ∫ x in Ω, flux j x *
          (fderiv ℝ φ x) (EuclideanSpace.single j 1)) =
        ∫ x in Ω, g x * φ x) :
    ∀ φ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∑ j : Fin d,
        ∫ x in Ω, dflux j x *
          (fderiv ℝ φ x) (EuclideanSpace.single j 1)) =
        ∫ x in Ω, dg x * φ x := by
  intro φ hφ hcφ hsφ

  let Dφ : Fin d → E → ℝ :=
    fun j x => (fderiv ℝ φ x) (EuclideanSpace.single j 1)

  have hD (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (Dφ j) :=
    (divergence_test_partial_properties hφ hcφ j).1
  have hcD (j : Fin d) : HasCompactSupport (Dφ j) :=
    (divergence_test_partial_properties hφ hcφ j).2.1
  have hsD (j : Fin d) : tsupport (Dφ j) ⊆ Ω :=
    (divergence_test_partial_properties hφ hcφ j).2.2.trans hsφ

  have hDD (j k : Fin d) :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ (Dφ j) x)
          (EuclideanSpace.single k 1)) :=
    (divergence_test_partial_properties (hD j) (hcD j) k).1
  have hcDD (j k : Fin d) :
      HasCompactSupport
        (fun x => (fderiv ℝ (Dφ j) x)
          (EuclideanSpace.single k 1)) :=
    (divergence_test_partial_properties (hD j) (hcD j) k).2.1

  have hflux_test_integrable (j : Fin d) :
      Integrable (fun x => flux j x * Dφ j x)
        (volume.restrict Ω) :=
    divergence_test_product_integrable (hflux j) (hD j) (hcD j)
  have hdflux_test_integrable (j : Fin d) :
      Integrable (fun x => dflux j x * Dφ j x)
        (volume.restrict Ω) :=
    divergence_test_product_integrable (hdflux j) (hD j) (hcD j)
  have hflux_mixed_integrable (j k : Fin d) :
      Integrable
        (fun x => flux j x *
          (fderiv ℝ (Dφ k) x) (EuclideanSpace.single i 1))
        (volume.restrict Ω) :=
    divergence_test_product_integrable (hflux j) (hDD k i) (hcDD k i)
  have hflux_original_partial_test_integrable (j : Fin d) :
      Integrable
        (fun x => flux j x *
          (fderiv ℝ (Dφ i) x) (EuclideanSpace.single j 1))
        (volume.restrict Ω) :=
    divergence_test_product_integrable (hflux j) (hDD i j) (hcDD i j)
  have hg_test_integrable :
      Integrable (fun x => g x * φ x) (volume.restrict Ω) :=
    divergence_test_product_integrable hg hφ hcφ
  have hg_partial_test_integrable :
      Integrable (fun x => g x * Dφ i x) (volume.restrict Ω) :=
    divergence_test_product_integrable hg (hD i) (hcD i)
  have hdg_test_integrable :
      Integrable (fun x => dg x * φ x) (volume.restrict Ω) :=
    divergence_test_product_integrable hdg hφ hcφ

  have hterm (j : Fin d) :
      (∫ x in Ω, dflux j x * Dφ j x) =
        -(∫ x in Ω, flux j x *
          (fderiv ℝ (Dφ i) x) (EuclideanSpace.single j 1)) := by
    have hw := hweakFlux j (Dφ j) (hD j) (hcD j) (hsD j)
    have hmixed :
        (∫ x in Ω, flux j x *
          (fderiv ℝ (Dφ j) x) (EuclideanSpace.single i 1)) =
        (∫ x in Ω, flux j x *
          (fderiv ℝ (Dφ i) x) (EuclideanSpace.single j 1)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun t : ℝ => flux j x * t)
        (smooth_test_mixed_partials hφ i j x)
    rw [hmixed] at hw
    linarith

  have he := heq (Dφ i) (hD i) (hcD i) (hsD i)
  have hgw := hweakG φ hφ hcφ hsφ

  change (∑ j : Fin d, ∫ x in Ω, dflux j x * Dφ j x) =
    ∫ x in Ω, dg x * φ x
  calc
    (∑ j : Fin d, ∫ x in Ω, dflux j x * Dφ j x) =
        ∑ j : Fin d,
          -(∫ x in Ω, flux j x *
            (fderiv ℝ (Dφ i) x) (EuclideanSpace.single j 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hterm j
    _ = -(∑ j : Fin d,
          ∫ x in Ω, flux j x *
            (fderiv ℝ (Dφ i) x) (EuclideanSpace.single j 1)) := by
      rw [Finset.sum_neg_distrib]
    _ = -(∫ x in Ω, g x * Dφ i x) := by
      rw [he]
    _ = ∫ x in Ω, dg x * φ x := by
      change (∫ x in Ω, g x * Dφ i x) =
        -(∫ x in Ω, dg x * φ x) at hgw
      rw [hgw, neg_neg]

end RadialPower.ProjectionBoundaryRegularity

#print axioms RadialPower.ProjectionBoundaryRegularity.divergence_test_partial_properties
#print axioms RadialPower.ProjectionBoundaryRegularity.divergence_test_product_integrable
#print axioms RadialPower.ProjectionBoundaryRegularity.projection_weak_divergence_derivative
