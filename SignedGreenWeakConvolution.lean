import SignedGreenBoundedConvolution
import ProjectionClassicalInterior

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Convolution

namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity.ClassicalBridge

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Fubini for the literal convolution and a compact continuous test. -/
theorem integral_test_convolution {k g : E → ℝ} (hk : Integrable k) (hg : Integrable g)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * (∫ y, g y * k (x-y))) =
      ∫ y, (∫ t, k t * φ (t+y)) * g y := by
  let J (x y : E) : ℝ := φ x * (k (x-y) * g y)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ
  have hj : Integrable (Function.uncurry J) (volume.prod volume) := by
    have hb := (hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ).flip hk).bdd_smul
      C (hφ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p : E×E => hC p.1)
    exact hb
  have hl (x : E) : (∫ y, J x y) = φ x * (∫ y, g y * k (x-y)) := by
    dsimp [J]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  have hr (y : E) : (∫ x, J x y) = (∫ t, k t * φ (t+y)) * g y := by
    calc
      _ = (∫ x, φ x * k (x-y)) * g y := by
        simp only [J,← mul_assoc,integral_mul_const]
      _ = _ := by
        rw [← integral_add_right_eq_self (fun x : E => φ x * k (x-y)) y]
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by simp only [add_sub_cancel_right,mul_comm]
  calc
    _ = ∫ x, ∫ y, J x y := integral_congr_ae (Eventually.of_forall fun x => (hl x).symm)
    _ = ∫ y, ∫ x, J x y := integral_integral_swap hj
    _ = _ := integral_congr_ae (Eventually.of_forall hr)

/-- True distributional differentiation commutes with this literal L1 convolution. -/
theorem weakPartial_convolution {k g ki : E → ℝ} (hk : Integrable k)
    (hg : Integrable g) (hki : Integrable ki) {i : Fin d}
    (hw : DeGiorgi.HasWeakPartialDeriv i ki k univ) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => ∫ y, g y * ki (x-y))
      (fun x => ∫ y, g y * k (x-y)) univ := by
  intro φ hφ hc _hs
  simp only [Measure.restrict_univ]
  let e := EuclideanSpace.single i (1 : ℝ)
  have hD : Continuous (fun x => fderiv ℝ φ x e) :=
    ((hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hp := integral_test_convolution hk hg hD (hc.fderiv_apply ℝ e)
  have hq := integral_test_convolution hki hg hφ.continuous hc
  have hs (y : E) : (∫ t, k t * fderiv ℝ φ (t+y) e) =
      -(∫ t, ki t * φ (t+y)) := by
    have htest : ContDiff ℝ (⊤ : ℕ∞) (fun t : E => φ (t+y)) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hcompact := hc.comp_homeomorph (Homeomorph.addRight y)
    have hh := hw (fun t => φ (t+y)) htest hcompact (subset_univ _)
    simpa only [Measure.restrict_univ,fderiv_comp_add_right,e] using hh
  calc
    (∫ x, (∫ y, g y * k (x-y)) * fderiv ℝ φ x e) =
        ∫ y, (∫ t, k t * fderiv ℝ φ (t+y) e) * g y := by
      simpa only [mul_comm] using hp
    _ = ∫ y, -((∫ t, ki t * φ (t+y)) * g y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by dsimp only; rw [hs,neg_mul]
    _ = -(∫ y, (∫ t, ki t * φ (t+y)) * g y) := integral_neg _
    _ = -(∫ x, (∫ y, g y * ki (x-y)) * φ x) := by
      congr 1
      simpa only [mul_comm] using hq.symm

/-- An actual integrable weak gradient gives the bounded-forcing convolution
its genuine continuous Frechet derivative. -/
theorem bounded_convolution_C1_of_integrable_weak_gradient
    {k g : E → ℝ} {G : E → E} (hk : Integrable k) (hG : Integrable G)
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun x => G x i) k univ)
    (hg : Integrable g) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) :
    ContDiff ℝ 1 (fun x => ∫ y, g y * k (x-y)) ∧
    (∀ x, HasFDerivAt (fun x => ∫ y, g y * k (x-y))
      (innerSL ℝ (∫ y, g y • G (x-y))) x) ∧
    (∀ x, ‖fderiv ℝ (fun x => ∫ y, g y * k (x-y)) x‖ ≤ M * ∫ y, ‖G y‖) := by
  let u := fun x => ∫ y, g y * k (x-y)
  let D := fun x => ∫ y, g y • G (x-y)
  have hu : Continuous u := bounded_convolution_continuous hk hg.aestronglyMeasurable hM hb
  have hD : Continuous D := bounded_convolution_continuous hG hg.aestronglyMeasurable hM hb
  have hcomp (i : Fin d) : Integrable (fun y => G y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hG
  have hcoord (x : E) (i : Fin d) : D x i = ∫ y, g y * G (x-y) i := by
    have hi := (bounded_convolution_uniform_bound hG hg.aestronglyMeasurable hb x).1
    exact ((EuclideanSpace.proj i).integral_comp_comm hi).symm
  have hweak (i : Fin d) : DeGiorgi.HasWeakPartialDeriv i (fun x => D x i) u univ := by
    simpa only [hcoord] using weakPartial_convolution hk hg (hcomp i) (hw i)
  have hd (x : E) : HasFDerivAt u (innerSL ℝ (D x)) x :=
    hasFDerivAt_of_continuous_weak_partials isOpen_univ hu hD hweak (mem_univ x)
  refine ⟨?_,hd,?_⟩
  · apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (hd x).differentiableAt,?_⟩
    have he : fderiv ℝ u = fun x => innerSL ℝ (D x) := funext fun x => (hd x).fderiv
    rw [he]
    exact (innerSL ℝ).continuous.comp hD
  · intro x
    rw [(hd x).fderiv,innerSL_apply_norm]
    exact (bounded_convolution_uniform_bound hG hg.aestronglyMeasurable hb x).2

end RadialPower.SignedGreen
