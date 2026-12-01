import FiniteExpansionJointCentralNorm
import FiniteExpansionUniformBoundedTransfer
import FiniteExpansionUniformNormTransfer
import FiniteExpansionJointPotentialEquations
import FiniteExpansionJointSourceCoefficientContinuity
import FiniteExpansionCentralPotentialCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- One common radius and constant control the genuine central derivative
in the complete radial logarithmic norm, for all nearby ratios and shifts. -/
theorem Solution.centeredRatioCentral_full_log_bounded_uniform_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      RadialLogBounded (weightedProfileReal (sol.complexPotentialDataU hs)
        ((RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((Real.sqrt ρ,p.1),p.2)-
          RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((0,p.1),p.2)-
          ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
            RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((t,p.1),p.2)) 0)).1)) ∧
      RadialLogBounded (weightedProfileReal (sol.complexPotentialDataV hs)
        ((RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((Real.sqrt ρ,p.1),p.2)-
          RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((0,p.1),p.2)-
          ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
            RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((t,p.1),p.2)) 0)).2)) ∧
      radialLogNorm (weightedProfileReal (sol.complexPotentialDataU hs)
        ((RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((Real.sqrt ρ,p.1),p.2)-
          RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((0,p.1),p.2)-
          ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
            RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((t,p.1),p.2)) 0)).1))+
      radialLogNorm (weightedProfileReal (sol.complexPotentialDataV hs)
        ((RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((Real.sqrt ρ,p.1),p.2)-
          RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((0,p.1),p.2)-
          ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
            RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((t,p.1),p.2)) 0)).2)) ≤ C*ρ^2 := by
  obtain ⟨bL,CL,hbL,hCL,hbLκ,hL⟩ := sol.ratioCentralSources_parameter_uniform_L1_remainder hs hκ
  obtain ⟨bT,CT,hbT,hCT,hT⟩ := sol.centeredRatioBranch_uniform_central_remainder hs hκ
  obtain ⟨bG,hbG,hG⟩ := RadialPower.positive_closed_ball_of_eventually_zero
    ((sol.centeredRatioCentralSources_continuous_eventually hs hκ).and
      (sol.centeredRatio_central_potential_equations hs hκ))
  obtain ⟨bZ,hbZ,hZ⟩ := RadialPower.positive_closed_ball_of_eventually_zero
    (sol.centeredRatioCentralSourceCoefficients_continuous_eventually hs hκ)
  let b := min (min bL bT) (min bG bZ)
  have hb : 0 < b := lt_min (lt_min hbL hbT) (lt_min hbG hbZ)
  have hbL' : b ≤ bL := (min_le_left _ _).trans (min_le_left _ _)
  have hbT' : b ≤ bT := (min_le_left _ _).trans (min_le_right _ _)
  have hbG' : b ≤ bG := (min_le_right _ _).trans (min_le_left _ _)
  have hbZ' : b ≤ bZ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,4*CL,hb,by positivity,?_⟩
  intro p hp ρ hρ
  let dV := sol.complexPotentialDataV hs
  let dU := sol.complexPotentialDataU hs
  let ΓV := sol.ratioCentralPotentialChartV hs (κ+p.1)
  let ΓU := sol.ratioCentralPotentialChartU hs (κ+p.1)
  let F := RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ)
  let Y := fun x => F ((Real.sqrt x,p.1),p.2)
  let c := (1/2:ℝ) • iteratedDeriv 2 (fun t => F ((t,p.1),p.2)) 0
  let fV := fun x r => dV.centralSource ΓV (Real.sqrt x,p.2) r
  let fU := fun x r => dU.centralSource ΓU (Real.sqrt x,p.2) r
  let ZV := dV.centralSourceCoefficient ΓV p.2
  let ZU := dU.centralSourceCoefficient ΓU p.2
  have hp1 : |p.1| ≤ b := (norm_fst_le p).trans hp
  have hp2 : |p.2| ≤ b := (norm_snd_le p).trans hp
  have hSource (x : ℝ) (hx : x ∈ Icc 0 (b^2)) :
      dV.CentralL1QuadraticBound ΓV CL p.2 x ∧ dU.CentralL1QuadraticBound ΓU CL p.2 x := by
    apply hL (κ+p.1) (by simpa only [add_sub_cancel_left] using hp1.trans hbL')
      p.2 (hp2.trans hbL') x
    exact ⟨hx.1,hx.2.trans (pow_le_pow_left₀ hb.le hbL' 2)⟩
  have hGood (x : ℝ) (hx : x ∈ Icc 0 (b^2)) := hG ((Real.sqrt x,p.1),p.2) (by
    have hsqrt : |Real.sqrt x| ≤ b := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_iff).mpr ⟨hb.le,hx.2⟩
    have hn : ‖((Real.sqrt x,p.1),p.2)‖ ≤ b := by
      simpa only [Prod.norm_def,Real.norm_eq_abs] using max_le (max_le hsqrt hp1) hp2
    exact hn.trans hbG')
  have hCoef := hZ p (hp.trans hbZ')
  have hzero : (0:ℝ)∈Icc 0 (b^2) := ⟨le_rfl,sq_nonneg _⟩
  have toSet (f : ℝ → ℝ)
      (hi : Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r*|f r|) positiveRadiusMeasure) :
      IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hi
  have hValue (x : ℝ) (hx : x ∈ Icc 0 (b^2)) : ‖Y x-Y 0-x • c‖ ≤ CT*x^2 := by
    simpa only [Y,F,c,Real.sqrt_zero] using hT p (hp.trans hbT') x
      ⟨hx.1,hx.2.trans (pow_le_pow_left₀ hb.le hbT' 2)⟩
  have hNormV := dV.full_log_remainder_bounded_of_source_and_value_bounds
    (y := fun x => (Y x).1) (c := c.1) (f := fV) (Z := ZV)
    (δ := b^2) (C := CL) (D := CT) (sq_pos_of_pos hb)
    (fun x hx => (norm_fst_le (Y x-Y 0-x • c)).trans (hValue x hx))
    hCoef.1 (toSet ZV (hSource 0 hzero).1.2.2.1)
    (fun x hx => (hGood x hx).1.1)
    (fun x hx => toSet (fV x) (hSource x hx).1.1)
    (fun x hx => by
      have hh := (hSource x hx).1
      constructor
      · simpa only [fV,Real.sqrt_zero,ZV] using
          toSet (fun r => dV.centralSource ΓV (Real.sqrt x,p.2) r-
            dV.centralSource ΓV (0,p.2) r-x*ZV r) hh.2.2.2.1
      · have hi := hh.2.2.2.2
        rw [positiveRadius_integral_eq (fun r => radialSourceWeight r*
          |dV.centralSource ΓV (Real.sqrt x,p.2) r-dV.centralSource ΓV (0,p.2) r-x*ZV r|)] at hi
        simpa only [fV,Real.sqrt_zero,ZV] using hi)
    (fun x hx => (hGood x hx).2.1) ρ hρ
  have hNormU := dU.full_log_remainder_bounded_of_source_and_value_bounds
    (y := fun x => (Y x).2) (c := c.2) (f := fU) (Z := ZU)
    (δ := b^2) (C := CL) (D := CT) (sq_pos_of_pos hb)
    (fun x hx => (norm_snd_le (Y x-Y 0-x • c)).trans (hValue x hx))
    hCoef.2 (toSet ZU (hSource 0 hzero).2.2.2.1)
    (fun x hx => (hGood x hx).1.2)
    (fun x hx => toSet (fU x) (hSource x hx).2.1)
    (fun x hx => by
      have hh := (hSource x hx).2
      constructor
      · simpa only [fU,Real.sqrt_zero,ZU] using
          toSet (fun r => dU.centralSource ΓU (Real.sqrt x,p.2) r-
            dU.centralSource ΓU (0,p.2) r-x*ZU r) hh.2.2.2.1
      · have hi := hh.2.2.2.2
        rw [positiveRadius_integral_eq (fun r => radialSourceWeight r*
          |dU.centralSource ΓU (Real.sqrt x,p.2) r-dU.centralSource ΓU (0,p.2) r-x*ZU r|)] at hi
        simpa only [fU,Real.sqrt_zero,ZU] using hi)
    (fun x hx => (hGood x hx).2.2) ρ hρ
  refine ⟨?_,?_,?_⟩
  · have hh := hNormV.1
    change RadialLogBounded (weightedProfileReal (sol.complexPotentialDataU hs)
      (Y ρ-Y 0-ρ • c).1) at hh
    simpa only [Y,F,c,Real.sqrt_zero] using hh
  · have hh := hNormU.1
    change RadialLogBounded (weightedProfileReal (sol.complexPotentialDataV hs)
      (Y ρ-Y 0-ρ • c).2) at hh
    simpa only [Y,F,c,Real.sqrt_zero] using hh
  have hsum := add_le_add hNormV.2 hNormU.2
  change radialLogNorm (weightedProfileReal (sol.complexPotentialDataU hs) (Y ρ-Y 0-ρ • c).1)+
    radialLogNorm (weightedProfileReal (sol.complexPotentialDataV hs) (Y ρ-Y 0-ρ • c).2) ≤ _ at hsum
  simpa only [Y,F,c,Real.sqrt_zero] using hsum.trans_eq (by ring)

end RadialShooting

#print axioms RadialShooting.Solution.centeredRatioCentral_full_log_bounded_uniform_remainder
