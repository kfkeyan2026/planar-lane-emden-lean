import ProjectionGraphCutoffCoefficientHigher
import ProjectionGraphCutoffSourceRegularity
import ProjectionWeakSecondLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

theorem smoothGradField_eq_zero_off_tsupport {η : EuclideanPlane → ℝ}
    {x : EuclideanPlane} (hx : x ∉ tsupport η) : DeGiorgi.smoothGradField η x = 0 := by
  ext i
  simp only [DeGiorgi.smoothGradField,PiLp.toLp_apply,fderiv_of_notMem_tsupport ℝ hx,
    zero_apply,PiLp.zero_apply]

theorem nested_cutoff_forcing_eq_ae {S T D : Set EuclideanPlane}
    (hT : IsOpen T) (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v η f : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D)
    (hs : tsupport η ∩ T ⊆ D) (χ : ℝ → ℝ) :
    (∀ j : Fin 2, (fun x => cutoffFlux S (graphCoefficientField χ) u η x j)
      =ᵐ[volume.restrict T]
      (fun x => v x*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j)) ∧
    cutoffForcing S (graphCoefficientField χ) wu.weakGrad f η =ᵐ[volume.restrict T]
      (fun x => η x*f x-
        ⟪graphCoefficientField χ x (wv.weakGrad x),DeGiorgi.smoothGradField η x⟫_ℝ) := by
  have hgrad (j : Fin 2) : ∀ᵐ x ∂volume, x ∈ D → wv.weakGrad x j = wu.weakGrad x j :=
    (ae_restrict_iff' hD.measurableSet).mp (weakGrad_eq_ae_on_eqOn hD hDS hDT wu wv he j)
  constructor
  · intro j
    filter_upwards [ae_restrict_mem hT.measurableSet] with x hxT
    by_cases hx : x ∈ tsupport η
    · have hxD := hs ⟨hx,hxT⟩
      simp only [cutoffFlux,PiLp.smul_apply,smul_eq_mul,indicator_of_mem (hDS hxD),he hxD]
    · simp only [cutoffFlux,smoothGradField_eq_zero_off_tsupport hx,map_zero,smul_zero,
        PiLp.zero_apply,mul_zero]
  · have h0 := (hgrad 0).filter_mono (ae_restrict_le (s := T))
    have h1 := (hgrad 1).filter_mono (ae_restrict_le (s := T))
    filter_upwards [ae_restrict_mem hT.measurableSet,h0,h1] with x hxT hx0 hx1
    by_cases hx : x ∈ tsupport η
    · have hxD := hs ⟨hx,hxT⟩
      have hg : wv.weakGrad x = wu.weakGrad x := by
        ext j
        fin_cases j
        · exact hx0 hxD
        · exact hx1 hxD
      simp only [cutoffForcing,indicator_of_mem (hDS hxD),hg]
    · simp only [cutoffForcing,image_eq_zero_of_notMem_tsupport hx,
        smoothGradField_eq_zero_off_tsupport hx,zero_mul,inner_zero_right,sub_zero]

/-- Outer genuine H2 regularity gives the literal inner localization flux
two Sobolev orders and the literal scalar forcing one Sobolev order. -/
theorem nested_cutoff_sources_memW2_W12 {S T D : Set EuclideanPlane}
    (hT : IsOpen T) (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v η f : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D)
    (hH2 : ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) T)
    (hs : tsupport η ∩ T ⊆ D) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    (hη : ContDiff ℝ 3 η) (hc : HasCompactSupport η) (hf : ContDiff ℝ 1 f) :
    (∀ j : Fin 2, MemW2 (fun x => cutoffFlux S (graphCoefficientField χ) u η x j) T) ∧
    DeGiorgi.MemW1p 2 (cutoffForcing S (graphCoefficientField χ) wu.weakGrad f η) T := by
  obtain ⟨hF,hg⟩ := nested_cutoff_forcing_eq_ae hT hD hDS hDT wu wv he hs χ
  constructor
  · intro j
    exact (graph_cutoff_flux_memW2 hT hχ ⟨wv,hH2⟩ hη hc j).congr_ae (hF j).symm
  · have hηf := (compactC1SobolevWitness hT
        ((hη.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).mul hf) hc.mul_right).memW1p
    have hpair := graph_cutoff_gradient_pairing_memW12 hT (hχ.of_le (by norm_num))
      (hη.of_le (by norm_num)) hc hH2
    have hh := (hηf.someWitness.add (hpair.someWitness.smul (-1))).memW1p
    apply memW12_congr_ae hh
    filter_upwards [hg] with x hx
    change η x*f x+(-1)*_ = _
    rw [hx]
    ring

end RadialPower.ProjectionBoundaryGeometry
