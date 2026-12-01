import Mathlib
import PaperActualLogPotentialCompactness
import PaperLogInverseUniformTail
import PaperLogInversePotentialBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace PlanarArxiv.LogInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (E →ᵇ ℝ)

private theorem bridgePotential_const_mul (a : ℝ) (g : E → ℝ) (y : E) :
    bridgePotential (fun z => a * g z) y = a * bridgePotential g y := by
  have h :
      (fun z : E => Real.log (‖y - z‖ / ‖z‖) * (a * g z)) =
        (fun z : E => a * (Real.log (‖y - z‖ / ‖z‖) * g z)) := by
    funext z
    ring
  unfold bridgePotential
  rw [h, integral_const_mul]
  ring

theorem PaperActualLogPotentialCompactness_scaled {ι : Type*}
    (m : ℝ) (hm : 2 < m) (A : ℝ) (hA : 0 ≤ A) (g : ι → E → ℝ)
    (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hEnvelope : ∀ i, ∀ᵐ z : E ∂volume,
      |g i z| ≤ A * (1 + ‖z‖) ^ (-m) * ell z) :
    ∃ F : ι → B,
      (∀ i y, F i y = bridgePotential (g i) y / ell y) ∧
        IsCompact (closure (Set.range F)) := by
  let D : ℝ := A + 1
  have hD : 0 < D := by
    dsimp [D]
    linarith
  have hAD : A ≤ D := by
    dsimp [D]
    linarith
  let q : ι → E → ℝ := fun i z => g i z / D
  have hq (i : ι) : AEStronglyMeasurable (q i) volume := by
    simpa only [q, div_eq_mul_inv] using (hg i).mul_const D⁻¹
  have hqEnvelope (i : ι) : ∀ᵐ z : E ∂volume,
      |q i z| ≤ (1 + ‖z‖) ^ (-m) * ell z := by
    filter_upwards [hEnvelope i] with z hz
    have hp : 0 ≤ (1 + ‖z‖) ^ (-m) := by positivity
    have he : 0 ≤ ell z := (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_ell z)
    change |g i z / D| ≤ _
    rw [abs_div, abs_of_pos hD]
    apply (div_le_iff₀ hD).2
    calc
      |g i z| ≤ A * (1 + ‖z‖) ^ (-m) * ell z := hz
      _ ≤ D * (1 + ‖z‖) ^ (-m) * ell z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAD hp) he
      _ = (1 + ‖z‖) ^ (-m) * ell z * D := by ring
  obtain ⟨F, hF, hCompact⟩ :=
    PaperActualLogPotentialCompactness m hm q hq hqEnvelope
  have hScale (i : ι) : (fun z => D * q i z) = g i := by
    funext z
    change D * (g i z / D) = g i z
    rw [mul_comm D, div_mul_cancel₀ _ hD.ne']
  let S : B → B := fun F₀ => D • F₀
  have hS : Continuous S := continuous_id.const_smul D
  refine ⟨fun i => S (F i), ?_, ?_⟩
  · intro i y
    change D * F i y = _
    rw [hF i y, ← hScale i, bridgePotential_const_mul]
    simp only [div_eq_mul_inv]
    ring
  · have hImage : IsCompact (S '' closure (Set.range F)) := hCompact.image hS
    refine hImage.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hImage.isClosed)
    rintro v ⟨i, rfl⟩
    exact ⟨F i, subset_closure ⟨i, rfl⟩, rfl⟩

theorem exists_compact_logPotentialOperator
    (m C : ℝ) (hm : 2 < m) (hC : 0 ≤ C)
    (b : E → ℝ) (hb : AEStronglyMeasurable b volume)
    (hd : ∀ z, |b z| ≤ C * (1 + ‖z‖) ^ (-m)) :
    ∃ T : B →L[ℝ] B,
      (∀ f y, T f y = bridgePotential (fun z => b z * (ell z * f z)) y / ell y) ∧
        IsCompactOperator T := by
  classical
  let g : B → E → ℝ := fun f z => b z * (ell z * f z)
  have hg (f : B) : AEStronglyMeasurable (g f) volume :=
    hb.mul (continuous_ell.mul f.continuous).measurable.aestronglyMeasurable
  have hEnvelope (f : B) (z : E) :
      |g f z| ≤ (C * ‖f‖) * (1 + ‖z‖) ^ (-m) * ell z := by
    have he : 0 ≤ ell z := (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_ell z)
    have hp : 0 ≤ (1 + ‖z‖) ^ (-m) := by positivity
    have hf : |f z| ≤ ‖f‖ := by
      simpa only [Real.norm_eq_abs] using
        (BoundedContinuousFunction.norm_coe_le_norm f z)
    change |b z * (ell z * f z)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg he]
    calc
      |b z| * (ell z * |f z|) ≤
          (C * (1 + ‖z‖) ^ (-m)) * (ell z * |f z|) :=
        mul_le_mul_of_nonneg_right (hd z) (mul_nonneg he (abs_nonneg _))
      _ ≤ (C * (1 + ‖z‖) ^ (-m)) * (ell z * ‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf he) (mul_nonneg hC hp)
      _ = (C * ‖f‖) * (1 + ‖z‖) ^ (-m) * ell z := by ring
  obtain ⟨K, _, hPrerequisites⟩ := PaperLogInverseUniformTailPrerequisites m hm
  have hIntegrable (f : B) (y : E) :
      Integrable (fun z : E => Real.log (‖y - z‖ / ‖z‖) * g f z) := by
    obtain ⟨_, hw, hBound⟩ :=
      hPrerequisites (C * ‖f‖) (g f) (mul_nonneg hC (norm_nonneg f))
        (hg f) (Filter.Eventually.of_forall (hEnvelope f))
    exact bridgePotential_integrable (g f) ((C * ‖f‖) * K) (hg f) hBound hw y
  have hAdd (f₁ f₂ : B) (y : E) :
      bridgePotential (g (f₁ + f₂)) y =
        bridgePotential (g f₁) y + bridgePotential (g f₂) y := by
    have h :
        (fun z : E => Real.log (‖y - z‖ / ‖z‖) * g (f₁ + f₂) z) =
          (fun z : E => Real.log (‖y - z‖ / ‖z‖) * g f₁ z +
            Real.log (‖y - z‖ / ‖z‖) * g f₂ z) := by
      funext z
      change Real.log (‖y - z‖ / ‖z‖) * (b z * (ell z * (f₁ z + f₂ z))) =
        Real.log (‖y - z‖ / ‖z‖) * (b z * (ell z * f₁ z)) +
          Real.log (‖y - z‖ / ‖z‖) * (b z * (ell z * f₂ z))
      ring
    simp only [bridgePotential]
    rw [h, integral_add (hIntegrable f₁ y) (hIntegrable f₂ y)]
    ring
  have hSmul (a : ℝ) (f : B) (y : E) :
      bridgePotential (g (a • f)) y = a * bridgePotential (g f) y := by
    have h : g (a • f) = fun z => a * g f z := by
      funext z
      change b z * (ell z * (a * f z)) = a * (b z * (ell z * f z))
      ring
    rw [h, bridgePotential_const_mul]
  have hRep (f : B) : ∃ F : B, ∀ y, F y = bridgePotential (g f) y / ell y := by
    obtain ⟨F, hF, _⟩ :=
      PaperActualLogPotentialCompactness_scaled m hm (C * ‖f‖)
        (mul_nonneg hC (norm_nonneg f)) (fun _ : Unit => g f)
        (fun _ => hg f) (fun _ => Filter.Eventually.of_forall (hEnvelope f))
    exact ⟨F (), hF ()⟩
  let R : B → B := fun f => Classical.choose (hRep f)
  have hR (f : B) (y : E) : R f y = bridgePotential (g f) y / ell y :=
    Classical.choose_spec (hRep f) y
  let L : B →ₗ[ℝ] B :=
    { toFun := R
      map_add' := by
        intro f₁ f₂
        apply BoundedContinuousFunction.ext
        intro y
        change R (f₁ + f₂) y = R f₁ y + R f₂ y
        rw [hR, hR, hR, hAdd, add_div]
      map_smul' := by
        intro a f
        apply BoundedContinuousFunction.ext
        intro y
        change R (a • f) y = a * R f y
        rw [hR, hR, hSmul]
        simp only [div_eq_mul_inv, mul_assoc] }
  let U := Metric.closedBall (0 : B) 1
  have hUnitEnvelope (f : U) : ∀ᵐ z : E ∂volume,
      |g (f : B) z| ≤ C * (1 + ‖z‖) ^ (-m) * ell z := by
    have hf := Metric.mem_closedBall.mp f.property
    rw [dist_zero_right] at hf
    have hCf : C * ‖(f : B)‖ ≤ C := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hC
    apply Filter.Eventually.of_forall
    intro z
    have hp : 0 ≤ (1 + ‖z‖) ^ (-m) := by positivity
    have he : 0 ≤ ell z := (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_ell z)
    exact (hEnvelope (f : B) z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf hp) he)
  obtain ⟨F, hF, hCompact⟩ :=
    PaperActualLogPotentialCompactness_scaled m hm C hC
      (fun f : U => g (f : B)) (fun f => hg (f : B)) hUnitEnvelope
  have hL : IsCompactOperator L := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact L zero_lt_one).2
    refine ⟨closure (Set.range F), hCompact, ?_⟩
    rintro v ⟨f, hf, rfl⟩
    apply subset_closure
    refine ⟨⟨f, hf⟩, ?_⟩
    apply BoundedContinuousFunction.ext
    intro y
    change F ⟨f, hf⟩ y = R f y
    exact (hF ⟨f, hf⟩ y).trans (hR f y).symm
  let T : B →L[ℝ] B := ContinuousLinearMap.mkOfIsCompactOperator hL
  refine ⟨T, ?_, ?_⟩
  · intro f y
    exact hR f y
  · exact hL

end PlanarArxiv.LogInverse
