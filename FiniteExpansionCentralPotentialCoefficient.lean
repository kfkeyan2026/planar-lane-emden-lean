import FiniteExpansionCentralPotentialEquation
import FiniteExpansionPotentialL1Derivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem positiveRadius_integral_eq (f : ℝ → ℝ) :
    (∫ r : Ioi (0:ℝ),f r ∂positiveRadiusMeasure)=∫ r in Ioi 0,f r :=
  integral_subtype_comap measurableSet_Ioi f

theorem Solution.ratioCentralSources_continuous_eventually {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ContinuousOn (sol.ratioCentralSourceV hs κ t) (Ici 0) ∧
      ContinuousOn (sol.ratioCentralSourceU hs κ t) (Ici 0) := by
  have hΓ := sol.ratioCentralPotentialCharts_contDiffAt hs κ 1
  have hΓ0 := sol.ratioCentralPotentialCharts_zero hs κ
  have hv := (sol.complexPotentialDataV hs).centralSource_continuousOn_eventually hΓ.1 hΓ0.1
  have hu := (sol.complexPotentialDataU hs).centralSource_continuousOn_eventually hΓ.2 hΓ0.2
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  exact ht.eventually (hv.and hu)

theorem Solution.ratioCentralPotentials_hasDerivWithinAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivWithinAt (fun ρ => (sol.complexPotentialDataV hs).banachPotential
      (fun r => Complex.ofReal (sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r)))
      ((sol.complexPotentialDataV hs).banachPotential
        (fun r => Complex.ofReal (sol.ratioCentralSourceCoefficientV hs κ r))) (Ici 0) 0 ∧
    HasDerivWithinAt (fun ρ => (sol.complexPotentialDataU hs).banachPotential
      (fun r => Complex.ofReal (sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r)))
      ((sol.complexPotentialDataU hs).banachPotential
        (fun r => Complex.ofReal (sol.ratioCentralSourceCoefficientU hs κ r))) (Ici 0) 0 := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := sol.ratioCentralSources_L1_remainder hs κ
  have hroot : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
  have hc := hroot.eventually (sol.ratioCentralSources_continuous_eventually hs κ)
  obtain ⟨ε,hε,hεc⟩ := Metric.mem_nhds_iff.mp hc
  let δ' := min δ (ε/2)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hc' (ρ : ℝ) (hρ : ρ ∈ Icc 0 δ') :
      ContinuousOn (sol.ratioCentralSourceV hs κ (Real.sqrt ρ)) (Ici 0) ∧
      ContinuousOn (sol.ratioCentralSourceU hs κ (Real.sqrt ρ)) (Ici 0) := by
    apply hεc
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hρ.1]
    exact lt_of_le_of_lt (hρ.2.trans (min_le_right _ _)) (by linarith)
  have hsmall (ρ : ℝ) (hρ : ρ ∈ Icc 0 δ') : ρ ∈ Icc 0 δ :=
    ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hbase := hb 0 ⟨le_rfl,hδ.le⟩
  have hZiV : IntegrableOn (fun r => radialSourceWeight r*|sol.ratioCentralSourceCoefficientV hs κ r|) (Ioi 0) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hbase.2.2.1
  have hZiU : IntegrableOn (fun r => radialSourceWeight r*|sol.ratioCentralSourceCoefficientU hs κ r|) (Ioi 0) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hbase.2.2.2.1
  have hcz := sol.ratioCentralSourceCoefficients_continuousOn hs hκ
  constructor
  · apply (sol.complexPotentialDataV hs).banachPotential_hasDerivWithinAt_of_source_L1 (C := C) hδ' hcz.1 hZiV
      (fun ρ hρ => (hc' ρ hρ).1)
      (fun ρ hρ => (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr (hb ρ (hsmall ρ hρ)).1)
    intro ρ hρ
    obtain ⟨_,_,_,_,hEV,hEU,hbound⟩ := hb ρ (hsmall ρ hρ)
    have hEU0 : 0 ≤ ∫ r : Ioi (0:ℝ), radialSourceWeight r*
        |sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceU hs κ 0 r-
          ρ*sol.ratioCentralSourceCoefficientU hs κ r| ∂positiveRadiusMeasure :=
      integral_nonneg (fun r => mul_nonneg (radialSourceWeight_nonneg r.property.le) (abs_nonneg _))
    have hboundV := (le_add_of_nonneg_right hEU0).trans hbound
    rw [positiveRadius_integral_eq (fun r => radialSourceWeight r*
      |sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceV hs κ 0 r-
        ρ*sol.ratioCentralSourceCoefficientV hs κ r|)] at hboundV
    exact ⟨by simpa only [Real.sqrt_zero] using
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hEV,
      by simpa only [Real.sqrt_zero] using hboundV⟩
  · apply (sol.complexPotentialDataU hs).banachPotential_hasDerivWithinAt_of_source_L1 (C := C) hδ' hcz.2 hZiU
      (fun ρ hρ => (hc' ρ hρ).2)
      (fun ρ hρ => (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr (hb ρ (hsmall ρ hρ)).2.1)
    intro ρ hρ
    obtain ⟨_,_,_,_,hEV,hEU,hbound⟩ := hb ρ (hsmall ρ hρ)
    have hEV0 : 0 ≤ ∫ r : Ioi (0:ℝ), radialSourceWeight r*
        |sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceV hs κ 0 r-
          ρ*sol.ratioCentralSourceCoefficientV hs κ r| ∂positiveRadiusMeasure :=
      integral_nonneg (fun r => mul_nonneg (radialSourceWeight_nonneg r.property.le) (abs_nonneg _))
    have hboundU := (le_add_of_nonneg_left hEV0).trans hbound
    rw [positiveRadius_integral_eq (fun r => radialSourceWeight r*
      |sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceU hs κ 0 r-
        ρ*sol.ratioCentralSourceCoefficientU hs κ r|)] at hboundU
    exact ⟨by simpa only [Real.sqrt_zero] using
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hEU,
      by simpa only [Real.sqrt_zero] using hboundU⟩

end RadialShooting

#print axioms RadialShooting.positiveRadius_integral_eq
#print axioms RadialShooting.Solution.ratioCentralSources_continuous_eventually
#print axioms RadialShooting.Solution.ratioCentralPotentials_hasDerivWithinAt
