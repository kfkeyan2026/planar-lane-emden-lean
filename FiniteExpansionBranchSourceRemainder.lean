import FiniteExpansionSourceL1Taylor
import FiniteExpansionCoefficientIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.ratioSources_even {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (κ r : ℝ) :
    (fun t => sol.ratioSourceV hs κ (-t) r) =ᶠ[𝓝 0] (fun t => sol.ratioSourceV hs κ t r) ∧
    (fun t => sol.ratioSourceU hs κ (-t) r) =ᶠ[𝓝 0] (fun t => sol.ratioSourceU hs κ t r) := by
  have he := sol.ratioSignedCurve_even hs κ
  constructor <;> filter_upwards [he] with t ht
  · simp only [Solution.ratioSourceV,ComplexPotentialData.squaredSource,ht,neg_sq]
  · simp only [Solution.ratioSourceU,ComplexPotentialData.squaredSource,ht,neg_div,neg_sq]

theorem ComplexPotentialData.squaredSource_zero (d : ComplexPotentialData) (r : ℝ) :
    d.squaredSource 0 r=Real.exp (d.base r) := by
  simp [ComplexPotentialData.squaredSource,ComplexPotentialData.powerArgument,
    RadialPower.parameterPower_zero,profileExtend]

/-- True weighted source error, integrated over the entire half-line;
constants are local to the fixed limiting solution and ratio. -/
theorem Solution.ratioSources_L1_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |sol.ratioSourceV hs κ (Real.sqrt ρ) r-Real.exp (sol.v r)-ρ*sol.coefficientSourceV hs κ r|)
        positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |sol.ratioSourceU hs κ (Real.sqrt ρ) r-Real.exp (sol.u r)-ρ*sol.coefficientSourceU hs κ r|)
        positiveRadiusMeasure ∧
      (∫ r : Ioi (0:ℝ), radialSourceWeight r *
        |sol.ratioSourceV hs κ (Real.sqrt ρ) r-Real.exp (sol.v r)-ρ*sol.coefficientSourceV hs κ r|
          ∂positiveRadiusMeasure)+
      (∫ r : Ioi (0:ℝ), radialSourceWeight r *
        |sol.ratioSourceU hs κ (Real.sqrt ρ) r-Real.exp (sol.u r)-ρ*sol.coefficientSourceU hs κ r|
          ∂positiveRadiusMeasure) ≤ C*ρ^2 := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  obtain ⟨δV,CV,hδV,hCV,hbV⟩ := (sol.complexPotentialDataV hs).squaredSource_curve_L1_remainder
    hK hV hη₀ hupperV (sol.ratioPotentialCurves_contDiffAt hs κ 4).1
    (sol.ratioPotentialCurves_zero hs κ).1 (fun r => (sol.ratioSources_even hs κ r).1)
    (sol.coefficientSources_continuous hs κ).1 (fun r _ => sol.ratioSourceV_half_second_deriv hs κ r)
  obtain ⟨δU,CU,hδU,hCU,hbU⟩ := (sol.complexPotentialDataU hs).squaredSource_curve_L1_remainder
    hK hU hη₀ hupperU (sol.ratioPotentialCurves_contDiffAt hs κ 4).2
    (sol.ratioPotentialCurves_zero hs κ).2 (fun r => (sol.ratioSources_even hs κ r).2)
    (sol.coefficientSources_continuous hs κ).2 (fun r _ => sol.ratioSourceU_half_second_deriv hs hκ r)
  refine ⟨min δV δU,CV+CU,lt_min hδV hδU,add_pos hCV hCU,?_⟩
  intro ρ hρ
  have hv := hbV ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hu := hbU ρ ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩
  simp only [ComplexPotentialData.squaredSource_zero] at hv hu
  refine ⟨hv.1,hu.1,?_⟩
  calc
    _ ≤ CV*ρ^2+CU*ρ^2 := add_le_add hv.2 hu.2
    _ = (CV+CU)*ρ^2 := by ring

end RadialShooting

#print axioms RadialShooting.Solution.ratioSources_even
#print axioms RadialShooting.ComplexPotentialData.squaredSource_zero
#print axioms RadialShooting.Solution.ratioSources_L1_remainder
