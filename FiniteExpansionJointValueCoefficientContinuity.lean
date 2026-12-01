import FiniteExpansionBranchSourceVariation
import FiniteExpansionJointRatioTaylor
import SourceValueRatioUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem valueSource_even_curve_continuousOn
    (d : ComplexPotentialData) {y : ℝ → LogProfileSpace} {a : ℝ}
    (ha : 0 ≤ a) (hy : ContDiffAt ℝ 4 y 0)
    (he : (fun t => y (-t)) =ᶠ[𝓝 0] y) :
    ContinuousOn
      (fun r => (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t => RadialPower.parameterPower (a * t ^ 2)
          (d.base r + weightedProfileReal d (y t) r)) 0)
      (Ici 0) := by
  have hformula (r : ℝ) :
      (1 / 2 : ℝ) * iteratedDeriv 2
          (fun t => RadialPower.parameterPower (a * t ^ 2)
            (d.base r + weightedProfileReal d (y t) r)) 0 =
        Real.exp (d.base r + weightedProfileReal d (y 0) r) *
          (weightedProfileReal d ((1 / 2 : ℝ) • iteratedDeriv 2 y 0) r -
            a * (d.base r + weightedProfileReal d (y 0) r) ^ 2 / 2) := by
    let A : LogProfileSpace →L[ℝ] ℝ := d.weightedRealEvaluation r
    have hz : ContDiffAt ℝ 4 (fun t => d.base r + A (y t)) 0 :=
      contDiffAt_const.add (A.contDiff.contDiffAt.comp 0 hy)
    have hze :
        (fun t => d.base r + A (y (-t))) =ᶠ[𝓝 0]
          (fun t => d.base r + A (y t)) := by
      filter_upwards [he] with t ht
      rw [ht]
    have hh := RadialPower.parameterPower_even_curve_half_second_deriv ha hz hze
    have hlin :
        iteratedDeriv 2 (fun t => A (y t)) 0 =
          A (iteratedDeriv 2 y 0) := by
      change (iteratedFDeriv ℝ 2 (A ∘ y) 0) (fun _ => (1 : ℝ)) = _
      rw [A.iteratedFDeriv_comp_left (hy.of_le (by norm_num)) le_rfl]
      rfl
    have hsmul :
        weightedProfileReal d ((1 / 2 : ℝ) • iteratedDeriv 2 y 0) r =
          (1 / 2 : ℝ) * weightedProfileReal d (iteratedDeriv 2 y 0) r := by
      change A ((1 / 2 : ℝ) • iteratedDeriv 2 y 0) =
        (1 / 2 : ℝ) * A (iteratedDeriv 2 y 0)
      rw [map_smul, smul_eq_mul]
    rw [iteratedDeriv_const_add (by norm_num : 0 < (2 : ℕ)), hlin] at hh
    rw [hsmul]
    simpa only [A, ComplexPotentialData.weightedRealEvaluation_apply] using hh
  have hb :
      ContinuousOn (fun r => d.base r + weightedProfileReal d (y 0) r)
        (Ici 0) :=
    d.base_continuous.add (weightedProfileReal_continuous d (y 0))
  have hresult :
      ContinuousOn
        (fun r => Real.exp (d.base r + weightedProfileReal d (y 0) r) *
          (weightedProfileReal d ((1 / 2 : ℝ) • iteratedDeriv 2 y 0) r -
            a * (d.base r + weightedProfileReal d (y 0) r) ^ 2 / 2))
        (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn hb).mul
      ((weightedProfileReal_continuous d
        ((1 / 2 : ℝ) • iteratedDeriv 2 y 0)).sub
        ((continuousOn_const.mul (hb.pow 2)).div_const 2))
  have hfun :
      (fun r => (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t => RadialPower.parameterPower (a * t ^ 2)
          (d.base r + weightedProfileReal d (y t) r)) 0) =
      (fun r => Real.exp (d.base r + weightedProfileReal d (y 0) r) *
        (weightedProfileReal d ((1 / 2 : ℝ) • iteratedDeriv 2 y 0) r -
          a * (d.base r + weightedProfileReal d (y 0) r) ^ 2 / 2)) :=
    funext hformula
  rw [hfun]
  exact hresult

theorem Solution.centeredRatioValueSourceCoefficients_continuous_eventually
    {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 0,
      ContinuousOn ((sol.complexPotentialDataV hs).sourceValueCoefficient
        (sol.ratioCentralPotentialChartV hs (κ+p.1)) p.2) (Ici 0) ∧
      ContinuousOn ((sol.complexPotentialDataU hs).sourceValueCoefficient
        (sol.ratioCentralPotentialChartU hs (κ+p.1)) p.2) (Ici 0) := by
  let F : (ℝ × ℝ) × ℝ → ComplexProfilePair :=
    sol.centeredRatioBranch hs κ
  let ι : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p => ((0, p.1), p.2)
  have hι : ContinuousAt ι 0 :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have hι0 : ι 0 = 0 := by
    ext <;> rfl
  have hιt : Tendsto ι (𝓝 0) (𝓝 0) := by
    rw [← hι0]
    exact hι.tendsto
  have hsmooth : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ),
      ContDiffAt ℝ 4 F z :=
    (sol.centeredRatioBranch_contDiffAt hs hκ 4).eventually
      (by norm_num)
  have heven :
      ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ),
        (fun w : (ℝ × ℝ) × ℝ => F ((-w.1.1, w.1.2), w.2))
          =ᶠ[𝓝 z] F :=
    eventually_eventually_nhds.mpr (sol.centeredRatioBranch_even hs hκ)
  have hpositive : ∀ᶠ p : ℝ × ℝ in 𝓝 0, 0 < κ + p.1 := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => κ + p.1) 0 :=
      continuousAt_const.add continuousAt_fst
    have hh := hc.eventually
      (Ioi_mem_nhds (show 0 < κ + (0 : ℝ × ℝ).1 by simpa using hκ))
    exact hh
  filter_upwards [hιt.eventually hsmooth, hιt.eventually heven, hpositive]
    with p hp he hpκ
  let σ : ℝ → (ℝ × ℝ) × ℝ := fun t => ((t, p.1), p.2)
  have hσ : ContDiffAt ℝ 4 σ 0 :=
    (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
  have hσ0 : σ 0 = ι p := rfl
  have hcurve : ContDiffAt ℝ 4 (fun t => F (σ t)) 0 := by
    rw [← hσ0] at hp
    exact hp.comp 0 hσ
  have hσt : Tendsto σ (𝓝 0) (𝓝 (ι p)) := by
    rw [← hσ0]
    exact hσ.continuousAt.tendsto
  have hcurveEven :
      (fun t => F (σ (-t))) =ᶠ[𝓝 0] (fun t => F (σ t)) := by
    filter_upwards [hσt.eventually he] with t ht
    exact ht
  have hVEven :
      (fun t => (F (σ (-t))).2) =ᶠ[𝓝 0]
        (fun t => (F (σ t)).2) := by
    filter_upwards [hcurveEven] with t ht
    exact congrArg Prod.snd ht
  have hUEven :
      (fun t => (F (σ (-t))).1) =ᶠ[𝓝 0]
        (fun t => (F (σ t)).1) := by
    filter_upwards [hcurveEven] with t ht
    exact congrArg Prod.fst ht
  have hV := valueSource_even_curve_continuousOn
    (sol.complexPotentialDataV hs)
    (y := fun t => (F (σ t)).2) (a := 1)
    (by norm_num) hcurve.snd hVEven
  have hU := valueSource_even_curve_continuousOn
    (sol.complexPotentialDataU hs)
    (y := fun t => (F (σ t)).1) (a := 1 / (κ + p.1))
    (by positivity) hcurve.fst hUEven
  have hVsource (t r : ℝ) :
      (sol.complexPotentialDataV hs).squaredSource
          (sol.ratioCentralPotentialChartV hs (κ + p.1) (t, p.2)) r =
        RadialPower.parameterPower (1 * t ^ 2)
          ((sol.complexPotentialDataV hs).base r +
            weightedProfileReal (sol.complexPotentialDataV hs) (F (σ t)).2 r) := by
    simp only [ComplexPotentialData.squaredSource,
      Solution.ratioCentralPotentialChartV, ComplexPotentialData.powerArgument,
      weightedProfileReal, F, σ, Solution.centeredRatioBranch, one_mul]
  have hUsource (t r : ℝ) :
      (sol.complexPotentialDataU hs).squaredSource
          (sol.ratioCentralPotentialChartU hs (κ + p.1) (t, p.2)) r =
        RadialPower.parameterPower ((1 / (κ + p.1)) * t ^ 2)
          ((sol.complexPotentialDataU hs).base r +
            weightedProfileReal (sol.complexPotentialDataU hs) (F (σ t)).1 r) := by
    simp only [ComplexPotentialData.squaredSource,
      Solution.ratioCentralPotentialChartU, ComplexPotentialData.powerArgument,
      weightedProfileReal, F, σ, Solution.centeredRatioBranch]
    rw [div_pow, Real.sq_sqrt hpκ.le]
    congr 1
    ring
  constructor
  · unfold ComplexPotentialData.sourceValueCoefficient
    simp_rw [hVsource]
    exact hV
  · unfold ComplexPotentialData.sourceValueCoefficient
    simp_rw [hUsource]
    exact hU

end RadialShooting

#print axioms RadialShooting.valueSource_even_curve_continuousOn
#print axioms RadialShooting.Solution.centeredRatioValueSourceCoefficients_continuous_eventually
