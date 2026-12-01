import LinearWeakPoissonDistribution
import LinearLocalRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.TransportCorrection

open ProjectedLinear ProjectionWeak

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weak_poisson_translated_test {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u f : E → ℝ}
    (hu : IsH01Poisson Ω f u)
    (c : E) (R : ℝ) (hball : ball c R ⊆ Ω)
    {φ : E → ℝ}
    (hφ : DeGiorgi.IsSmoothTestOn (ball (0 : E) R) φ) :
    (∫ y in ball (0 : E) R,
      u (c + y) * Laplacian.laplacian φ y) =
      -(∫ y in ball (0 : E) R, f (c + y) * φ y) := by
  let ψ : E → ℝ := fun x => φ (-c + x)

  have hψsupport : tsupport ψ ⊆ ball c R := by
    intro x hx
    change x ∈ tsupport (φ ∘ Homeomorph.addLeft (-c)) at hx
    rw [tsupport_comp_eq_preimage] at hx
    have hxφ : -c + x ∈ tsupport φ := hx
    have hxball := hφ.2.2 hxφ
    simpa [mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm] using hxball

  have hψ : DeGiorgi.IsSmoothTestOn Ω ψ := by
    refine ⟨?_, ?_, hψsupport.trans hball⟩
    · exact hφ.1.comp (contDiff_const.add contDiff_id)
    · change HasCompactSupport (fun x : E => φ (-c + x))
      convert! hφ.2.1.comp_homeomorph (Homeomorph.addLeft (-c)) using 1

  have hψzero : ∀ x : E, x ∉ ball c R → ψ x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hx (hψsupport h))

  have hΔψzero :
      ∀ x : E, x ∉ ball c R → Laplacian.laplacian ψ x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hx (hψsupport
        (DifferentialGeometry.Analysis.tsupport_laplacian_subset ψ h)))

  have hu_ball :
      (∫ x in Ω, u x * Laplacian.laplacian ψ x) =
        ∫ x in ball c R, u x * Laplacian.laplacian ψ x := by
    calc
      (∫ x in Ω, u x * Laplacian.laplacian ψ x) =
          ∫ x, u x * Laplacian.laplacian ψ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [hΔψzero x (fun h => hx (hball h)), mul_zero]
      _ = ∫ x in ball c R, u x * Laplacian.laplacian ψ x := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [hΔψzero x hx, mul_zero]

  have hf_ball :
      (∫ x in Ω, f x * ψ x) =
        ∫ x in ball c R, f x * ψ x := by
    calc
      (∫ x in Ω, f x * ψ x) = ∫ x, f x * ψ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [hψzero x (fun h => hx (hball h)), mul_zero]
      _ = ∫ x in ball c R, f x * ψ x := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [hψzero x hx, mul_zero]

  have hpre :
      (fun y : E => c + y) ⁻¹' ball c R = ball (0 : E) R := by
    ext y
    simp [mem_ball, dist_eq_norm, sub_eq_add_neg]

  have hm :
      MeasurePreserving (fun y : E => c + y)
        (volume.restrict (ball (0 : E) R))
        (volume.restrict (ball c R)) := by
    simpa only [hpre] using
      (measurePreserving_add_left (volume : Measure E) c).restrict_preimage_emb
        (Homeomorph.addLeft c).measurableEmbedding (ball c R)

  have hψtranslate (y : E) : ψ (c + y) = φ y := by
    simp [ψ]

  have hΔψtranslate (y : E) :
      Laplacian.laplacian ψ (c + y) = Laplacian.laplacian φ y := by
    simpa [ψ] using
      (ProjectedLinear.laplacian_translate_rescale
        φ (-c) (δ := (1 : ℝ)) one_ne_zero (c + y))

  have hu_translate :
      (∫ y in ball (0 : E) R,
        u (c + y) * Laplacian.laplacian φ y) =
        ∫ x in ball c R, u x * Laplacian.laplacian ψ x := by
    simpa only [Function.comp_def, hΔψtranslate] using
      hm.integral_comp (Homeomorph.addLeft c).measurableEmbedding
        (fun x => u x * Laplacian.laplacian ψ x)

  have hf_translate :
      (∫ y in ball (0 : E) R, f (c + y) * φ y) =
        ∫ x in ball c R, f x * ψ x := by
    simpa only [Function.comp_def, hψtranslate] using
      hm.integral_comp (Homeomorph.addLeft c).measurableEmbedding
        (fun x => f x * ψ x)

  have hweak := ProjectedLinear.isH01Poisson_distribution hΩ hb hu hψ
  rw [hu_ball, hf_ball] at hweak
  rw [hu_translate, hf_translate]
  exact hweak

end RadialPower.TransportCorrection
