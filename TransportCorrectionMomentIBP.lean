import TransportCorrectionCommutator
import SignedGreenClassicalWitness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RadialPower.TransportCorrection

open Residual.Spatial SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem compact_transport_moment_data {Ω : Set E} (hΩ : IsOpen Ω)
    {Q ζ u : E → ℝ} (hQ : ContDiff ℝ 1 Q) (hc : HasCompactSupport Q)
    (hs : tsupport Q ⊆ Ω) (hζ : ContDiff ℝ 1 ζ)
    (hu : ContDiffOn ℝ 1 u Ω) (i : Fin 2) :
    IntegrableOn (fun x => Q x * (ζ x * classicalPartial u i x)) Ω ∧
    IntegrableOn
      (fun x => (ζ x * classicalPartial Q i x +
        classicalPartial ζ i x * Q x) * u x) Ω ∧
    (∫ x in Ω, Q x * (ζ x * classicalPartial u i x)) =
      -(∫ x in Ω, (ζ x * classicalPartial Q i x +
        classicalPartial ζ i x * Q x) * u x) := by
  let φ : E → ℝ := fun x => ζ x * Q x
  have hφ : ContDiff ℝ 1 φ := hζ.mul hQ
  have hcφ : HasCompactSupport φ := by
    change HasCompactSupport (ζ * Q)
    exact hc.mul_left
  have hsφ : tsupport φ ⊆ Ω :=
    (tsupport_mul_subset_right : tsupport φ ⊆ tsupport Q).trans hs

  have hdu : ContinuousOn (classicalPartial u i) Ω := by
    unfold classicalPartial
    intro x hx
    exact
      (((hu x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv
        (by norm_num)).clm_apply continuousAt_const |>.continuousWithinAt

  have hdφ_cont : Continuous (classicalPartial φ i) := by
    unfold classicalPartial
    exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const

  have hcdφ : HasCompactSupport (classicalPartial φ i) := by
    unfold classicalPartial
    exact hcφ.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

  have hsdφ : tsupport (classicalPartial φ i) ⊆ Ω := by
    unfold classicalPartial
    exact (tsupport_fderiv_apply_subset ℝ
      (EuclideanSpace.single i 1)).trans hsφ

  have hdφ : ∀ x, classicalPartial φ i x =
      ζ x * classicalPartial Q i x + classicalPartial ζ i x * Q x := by
    intro x
    unfold classicalPartial
    have hd :=
      ((hζ.differentiable one_ne_zero x).hasFDerivAt.mul
        (hQ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (ζ * Q) x
      (EuclideanSpace.single i 1) = _
    rw [hd]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring

  have hduφ : Integrable (fun x => classicalPartial u i x * φ x) :=
    SignedGreen.integrable_mul_compact_test hdu hφ.continuous hcφ hsφ

  have hudφ : Integrable (fun x => u x * classicalPartial φ i x) :=
    SignedGreen.integrable_mul_compact_test
      hu.continuousOn hdφ_cont hcdφ hsdφ

  have huφ : Integrable (fun x => u x * φ x) :=
    SignedGreen.integrable_mul_compact_test
      hu.continuousOn hφ.continuous hcφ hsφ

  have hAf :
      (fun x => classicalPartial u i x * φ x) =
        (fun x => Q x * (ζ x * classicalPartial u i x)) := by
    funext x
    dsimp [φ]
    ring

  have hBf :
      (fun x => u x * classicalPartial φ i x) =
        (fun x => (ζ x * classicalPartial Q i x +
          classicalPartial ζ i x * Q x) * u x) := by
    funext x
    rw [hdφ x]
    ring

  have hA : Integrable (fun x => Q x * (ζ x * classicalPartial u i x)) := by
    rw [← hAf]
    exact hduφ

  have hB : Integrable
      (fun x => (ζ x * classicalPartial Q i x +
        classicalPartial ζ i x * Q x) * u x) := by
    rw [← hBf]
    exact hudφ

  have hibp :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := u) (g := φ) (v := EuclideanSpace.single i 1)
      (by simpa only [classicalPartial] using hduφ)
      (by simpa only [classicalPartial] using hudφ)
      huφ
      (fun x hx =>
        ((hu x (hsφ hx)).contDiffAt
          (hΩ.mem_nhds (hsφ hx))).differentiableAt one_ne_zero)
      (fun x _ => hφ.differentiable one_ne_zero x)

  change (∫ x, u x * classicalPartial φ i x) =
    -(∫ x, classicalPartial u i x * φ x) at hibp
  rw [hAf, hBf] at hibp

  have hsetA :
      (∫ x in Ω, Q x * (ζ x * classicalPartial u i x)) =
        ∫ x, Q x * (ζ x * classicalPartial u i x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxQ : x ∉ tsupport Q := fun h => hx (hs h)
    have hzero : Q x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hxQ).self_of_nhds
    rw [hzero, zero_mul]

  have hsetB :
      (∫ x in Ω, (ζ x * classicalPartial Q i x +
        classicalPartial ζ i x * Q x) * u x) =
        ∫ x, (ζ x * classicalPartial Q i x +
          classicalPartial ζ i x * Q x) * u x := by
    rw [← hBf]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxdφ : x ∉ tsupport (classicalPartial φ i) :=
      fun h => hx (hsdφ h)
    have hzero : classicalPartial φ i x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hxdφ).self_of_nhds
    rw [hzero, mul_zero]

  refine ⟨hA.integrableOn, hB.integrableOn, ?_⟩
  rw [hsetA, hsetB]
  linarith [hibp]

theorem compact_transport_moment_ibp {Ω : Set E} (hΩ : IsOpen Ω)
    {Q ζ u : E → ℝ} (hQ : ContDiff ℝ 1 Q) (hc : HasCompactSupport Q)
    (hs : tsupport Q ⊆ Ω) (hζ : ContDiff ℝ 1 ζ)
    (hu : ContDiffOn ℝ 1 u Ω) (i : Fin 2) :
    (∫ x in Ω, Q x * (ζ x * classicalPartial u i x)) =
      -(∫ x in Ω, (ζ x * classicalPartial Q i x +
        classicalPartial ζ i x * Q x) * u x) := by
  exact (compact_transport_moment_data hΩ hQ hc hs hζ hu i).2.2

/-- Convert an ordinary differentiated moment into its transported moment,
retaining both multiplier derivative and divergence term. hmoment is the
ordinary differentiated integral, not the claimed transport identity. -/
theorem differentiated_moment_transport_identity {Ω : Set E} (hΩ : IsOpen Ω)
    {Q ζ u Qp up : E → ℝ} (hQ : ContDiff ℝ 1 Q) (hc : HasCompactSupport Q)
    (hs : tsupport Q ⊆ Ω) (hζ : ContDiff ℝ 1 ζ)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hQp : IntegrableOn (fun x => Qp x * u x) Ω)
    (hup : IntegrableOn (fun x => Q x * up x) Ω)
    (hmoment : (∫ x in Ω, Qp x * u x + Q x * up x) = 0)
    (i : Fin 2) :
    (∫ x in Ω, Q x * (up x + ζ x * classicalPartial u i x)) =
      -(∫ x in Ω, (Qp x + ζ x * classicalPartial Q i x +
        classicalPartial ζ i x * Q x) * u x) := by
  obtain ⟨hA, hB, hibp⟩ :=
    compact_transport_moment_data hΩ hQ hc hs hζ hu i

  have hleft :
      (fun x => Q x * (up x + ζ x * classicalPartial u i x)) =
        (fun x => Q x * up x + Q x * (ζ x * classicalPartial u i x)) := by
    funext x
    ring

  have hright :
      (fun x => (Qp x + ζ x * classicalPartial Q i x +
        classicalPartial ζ i x * Q x) * u x) =
        (fun x => Qp x * u x +
          (ζ x * classicalPartial Q i x +
            classicalPartial ζ i x * Q x) * u x) := by
    funext x
    ring

  rw [integral_add hQp hup] at hmoment
  rw [hleft, hright, integral_add hup hA, integral_add hQp hB]
  linarith [hmoment, hibp]

end RadialPower.TransportCorrection
