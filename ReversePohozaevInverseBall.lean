import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology Pointwise

namespace RadialPower.ReversePohozaev

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem inverse_distance_ball_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (r : ℝ), 0 < r →
      IntegrableOn (fun y : E => ‖x-y‖⁻¹) (ball x r) ∧
      (∫ y in ball x r, ‖x-y‖⁻¹) ≤ C*r := by
  classical
  have hdim : Module.finrank ℝ E = 2 := by simp
  have hint (r : ℝ) :
      IntegrableOn (fun z : E => ‖z‖⁻¹) (ball 0 r) := by
    apply integrableOn_ball_of_norm_le_rpow
      (by simp : 1 ≤ Module.finrank ℝ E)
      (C := (1 : ℝ)) (α := (1 : ℝ))
    · rw [hdim]
      norm_num
    · exact Filter.Eventually.of_forall fun z => by
        simp [Real.rpow_neg_one]
    · exact measurable_norm.inv.aestronglyMeasurable
  let I : ℝ := ∫ z in ball (0 : E) 1, ‖z‖⁻¹
  have hI : 0 ≤ I := by
    exact integral_nonneg fun z => inv_nonneg.mpr (norm_nonneg z)
  refine ⟨I + 1, by linarith, ?_⟩
  intro x r hr
  let e : E ≃ₜ E :=
    { toEquiv :=
        { toFun := fun y => x - y
          invFun := fun y => x - y
          left_inv := fun y => by simp only [sub_sub_cancel]
          right_inv := fun y => by simp only [sub_sub_cancel] }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : MeasurableEmbedding (fun y : E => x - y) :=
    e.toMeasurableEquiv.measurableEmbedding
  have hm : MeasurePreserving (fun y : E => x - y) volume volume :=
    volume.measurePreserving_sub_left x
  have hpre :
      (fun y : E => x - y) ⁻¹' ball 0 r = ball x r := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero]
    rw [norm_sub_rev]
  have htrans :
      (∫ y in ball x r, ‖x - y‖⁻¹) =
        ∫ z in ball (0 : E) r, ‖z‖⁻¹ := by
    have h := hm.setIntegral_preimage_emb he
      (fun z : E => ‖z‖⁻¹) (ball 0 r)
    rwa [hpre] at h
  have hxint : IntegrableOn (fun y : E => ‖x - y‖⁻¹) (ball x r) := by
    have hmrestrict := hm.restrict_preimage_emb he (ball (0 : E) r)
    have h := (hmrestrict.integrable_comp_emb he).mpr (hint r)
    change IntegrableOn (fun y : E => ‖x - y‖⁻¹)
      ((fun y : E => x - y) ⁻¹' ball 0 r) at h
    rwa [hpre] at h
  have hball : r • ball (0 : E) 1 = ball (0 : E) r := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    rw [← div_eq_inv_mul, div_lt_iff₀ hr, one_mul]
  have hscale :
      (∫ z in ball (0 : E) r, ‖z‖⁻¹) = r * I := by
    have h := Measure.setIntegral_comp_smul_of_pos volume
      (fun z : E => ‖z‖⁻¹) (ball 0 1) hr
    rw [hball, hdim] at h
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev] at h
    rw [integral_mul_const] at h
    change I * r⁻¹ =
      (r ^ 2)⁻¹ * (∫ z in ball (0 : E) r, ‖z‖⁻¹) at h
    field_simp [hr.ne'] at h
    simpa only [one_div, mul_comm] using h.symm
  refine ⟨hxint, ?_⟩
  rw [htrans, hscale]
  nlinarith

end RadialPower.ReversePohozaev
