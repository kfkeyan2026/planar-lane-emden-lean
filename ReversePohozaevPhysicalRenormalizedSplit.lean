import ReversePohozaevActualRenormalizedRemainder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
open SignedGreen DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem integrable_planar_renormalized_kernel {f : E → ℝ}
    (hf : Continuous f) (hi : Integrable f) (x : E) :
    Integrable (fun y => f y*(Real.log ‖x-y‖-Real.log (1+‖y‖))) := by
  have hc := integrable_renormalized_log_kernel
    (hf.comp planeComplex.symm.continuous)
    (planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi) (planeComplex x)
  have h := planeComplex.measurePreserving.integrable_comp_of_integrable hc
  have he : ∀ y : E, ‖planeComplex x-planeComplex y‖=‖x-y‖ := by
    intro y
    rw [←map_sub,planeComplex.norm_map]
  change Integrable (fun y : E => f (planeComplex.symm (planeComplex y)) *
    (Real.log ‖planeComplex x-planeComplex y‖-Real.log (1+‖planeComplex y‖))) at h
  simpa only [LinearIsometryEquiv.symm_apply_apply,planeComplex.norm_map,he] using h

theorem planarRenormalizedPotential_eq_local_add_reference_sub_tail {f : E → ℝ}
    (hf : Continuous f) (hi : Integrable f) {R : ℝ} (hR : 0 < R) (x : E) :
    planarRenormalizedPotential f x =
      newtonPotential ((ball (0:E) (2*R)).indicator f) x +
        (2*Real.pi)⁻¹*(∫ y in ball (0:E) (2*R),f y*Real.log (1+‖y‖)) -
        (2*Real.pi)⁻¹*(∫ y in {y : E | 2*R < ‖y‖},
          f y*(Real.log ‖x-y‖-Real.log (1+‖y‖))) := by
  let fc : ℂ → ℝ := fun z => f (planeComplex.symm z)
  have hfc : Continuous fc := hf.comp planeComplex.symm.continuous
  have hfi : Integrable fc := planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  have hlocal := plane_newton_eq_complex_logarithmic ((ball (0:E) (2*R)).indicator f) x
  rw [complex_indicator_source_transport] at hlocal
  have hball : planeComplex ⁻¹' ball (0:ℂ) (2*R)=ball (0:E) (2*R) := by
    ext y
    simp only [mem_preimage,mem_ball,dist_zero_right,planeComplex.norm_map]
  have htail : planeComplex ⁻¹' T_R R={y : E | 2*R < ‖y‖} := by
    ext y
    simp only [mem_preimage,T_R,mem_ofPred_eq,planeComplex.norm_map]
  have hr := planeComplex.measurePreserving.setIntegral_preimage_emb
    planeComplex.toHomeomorph.measurableEmbedding
    (fun y : ℂ => fc y*Real.log (1+‖y‖)) (ball (0:ℂ) (2*R))
  simp only [hball,fc,LinearIsometryEquiv.symm_apply_apply,planeComplex.norm_map] at hr
  have ht := planeComplex.measurePreserving.setIntegral_preimage_emb
    planeComplex.toHomeomorph.measurableEmbedding
    (fun y : ℂ => fc y*(Real.log ‖planeComplex x-y‖-Real.log (1+‖y‖))) (T_R R)
  have he (y : E) : ‖planeComplex x-planeComplex y‖=‖x-y‖ := by
    rw [←map_sub,planeComplex.norm_map]
  simp only [htail,fc,LinearIsometryEquiv.symm_apply_apply,planeComplex.norm_map,he] at ht
  rw [planarRenormalizedPotential_eq_complex,
    renormalizedLogPotential_eq_local_add_reference_sub_tail hfc hfi hR]
  rw [←hlocal,←hr]
  unfold renormalizedLogTail
  rw [←ht]

theorem planar_closedBall_ae_eq_ball (r : ℝ) :
    (closedBall (0:E) r : Set E) =ᵐ[volume] ball 0 r := by
  have hn : ∀ᵐ x : E ∂volume, x ∉ sphere (0:E) r :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0:E) r)
  filter_upwards [hn] with x hx
  simp only [mem_sphere] at hx
  change (dist x 0 ≤ r) = (dist x 0 < r)
  exact propext ⟨fun h => lt_of_le_of_ne h hx,fun h => h.le⟩

end RadialPower.ReversePohozaev
