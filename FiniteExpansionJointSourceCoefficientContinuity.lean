import FiniteExpansionGeneralCentralSource
import FiniteExpansionJointRatioTaylor
import SourceCentralRatioUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set Filter PlanarRadial
open scoped Topology ContDiff

noncomputable section

namespace RadialShooting

theorem Solution.centeredRatioCentralSourceCoefficients_continuous_eventually
    {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      ContinuousOn ((sol.complexPotentialDataV hs).centralSourceCoefficient
        (sol.ratioCentralPotentialChartV hs (κ + p.1)) p.2) (Ici 0) ∧
      ContinuousOn ((sol.complexPotentialDataU hs).centralSourceCoefficient
        (sol.ratioCentralPotentialChartU hs (κ + p.1)) p.2) (Ici 0) := by
  let F : (ℝ × ℝ) × ℝ → ComplexProfilePair :=
    sol.centeredRatioBranch hs κ
  let ι : ℝ × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => ((0, p.1), p.2)
  have hι : ContinuousAt ι 0 :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have hι0 : ι 0 = 0 := by
    ext <;> rfl
  have hιt : Tendsto ι (𝓝 0) (𝓝 0) := by
    have ht := hι.tendsto
    rw [hι0] at ht
    exact ht
  have hF : ContDiffAt ℝ 4 F 0 :=
    sol.centeredRatioBranch_contDiffAt hs hκ 4
  have hE :
      (fun z : (ℝ × ℝ) × ℝ => F ((-z.1.1, z.1.2), z.2))
        =ᶠ[𝓝 0] F :=
    sol.centeredRatioBranch_even hs hκ
  have hFn : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), ContDiffAt ℝ 4 F z :=
    hF.eventually (by norm_num)
  have hEn :
      ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ),
        (fun w : (ℝ × ℝ) × ℝ => F ((-w.1.1, w.1.2), w.2))
          =ᶠ[𝓝 z] F :=
    hE.eventually_nhds
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 0, 0 < κ + p.1 := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => κ + p.1) 0 :=
      continuousAt_const.add continuousAt_fst
    exact hc.eventually
      (Ioi_mem_nhds (show 0 < κ + (0 : ℝ × ℝ).1 by simpa using hκ))
  filter_upwards [hιt.eventually hFn, hιt.eventually hEn, hpos]
    with p hpF hpE hpκ
  let g : ℝ × ℝ → (ℝ × ℝ) × ℝ :=
    fun z => ((z.1, p.1), p.2 + z.2)
  let y : ℝ × ℝ → ComplexProfilePair := fun z => F (g z)
  have hg : ContDiffAt ℝ 4 g 0 :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk
      (contDiffAt_const.add contDiffAt_snd)
  have hg0 : g 0 = ι p := by
    simp [g, ι]
  have hy : ContDiffAt ℝ 4 y 0 := by
    have hh : ContDiffAt ℝ 4 F (g 0) := by
      simpa only [hg0] using hpF
    exact hh.comp 0 hg
  have hgt : Tendsto g (𝓝 0) (𝓝 (ι p)) := by
    simpa only [hg0] using hg.continuousAt.tendsto
  have hey :
      (fun z : ℝ × ℝ => y (-z.1, z.2)) =ᶠ[𝓝 0] y := by
    filter_upwards [hpE.comp_tendsto hgt] with z hz
    exact hz
  have hyV : ContDiffAt ℝ 4 (fun z => (y z).2) 0 := hy.snd
  have hyU : ContDiffAt ℝ 4 (fun z => (y z).1) 0 := hy.fst
  have heV :
      (fun z : ℝ × ℝ => (y (-z.1, z.2)).2)
        =ᶠ[𝓝 0] (fun z => (y z).2) :=
    hey.fun_comp (fun v : ComplexProfilePair => v.2)
  have heU :
      (fun z : ℝ × ℝ => (y (-z.1, z.2)).1)
        =ᶠ[𝓝 0] (fun z => (y z).1) :=
    hey.fun_comp (fun v : ComplexProfilePair => v.1)
  have hV :=
    (sol.complexPotentialDataV hs).central_coefficient_linear_profile_continuousOn
      (a := 1) (by norm_num) hyV heV
  have hU :=
    (sol.complexPotentialDataU hs).central_coefficient_linear_profile_continuousOn
      (a := 1 / (κ + p.1)) (div_nonneg (by norm_num) hpκ.le) hyU heU
  have hpower (t : ℝ) :
      (t / Real.sqrt (κ + p.1)) ^ 2 =
        (1 / (κ + p.1)) * t ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpκ.le]
    ring
  constructor
  · have heq :
        (sol.complexPotentialDataV hs).centralSourceCoefficient
            (sol.ratioCentralPotentialChartV hs (κ + p.1)) p.2 =
          (fun r => (1 / 2 : ℝ) * iteratedDeriv 2
            (fun t => deriv (fun x => RadialPower.parameterPower (1 * t ^ 2)
              ((sol.complexPotentialDataV hs).base r +
                weightedProfileReal (sol.complexPotentialDataV hs)
                  ((y (t, x)).2) r)) 0) 0) := by
      funext r
      apply congrArg (fun f : ℝ → ℝ => (1 / 2 : ℝ) * iteratedDeriv 2 f 0)
      funext t
      change
        deriv (fun τ => RadialPower.parameterPower (t ^ 2)
          ((sol.complexPotentialDataV hs).base r +
            weightedProfileReal (sol.complexPotentialDataV hs)
              ((sol.ratioSquaredBranch hs (κ + p.1) (t, τ)).2) r)) p.2 =
        deriv (fun x => RadialPower.parameterPower (1 * t ^ 2)
          ((sol.complexPotentialDataV hs).base r +
            weightedProfileReal (sol.complexPotentialDataV hs)
              ((sol.ratioSquaredBranch hs (κ + p.1) (t, p.2 + x)).2) r)) 0
      simp only [one_mul]
      have hh := deriv_comp_const_add
        (fun τ : ℝ => RadialPower.parameterPower (t ^ 2)
          ((sol.complexPotentialDataV hs).base r +
            weightedProfileReal (sol.complexPotentialDataV hs)
              ((sol.ratioSquaredBranch hs (κ + p.1) (t, τ)).2) r))
        p.2 (0 : ℝ)
      simpa only [add_zero] using hh.symm
    rw [heq]
    exact hV
  · have heq :
        (sol.complexPotentialDataU hs).centralSourceCoefficient
            (sol.ratioCentralPotentialChartU hs (κ + p.1)) p.2 =
          (fun r => (1 / 2 : ℝ) * iteratedDeriv 2
            (fun t => deriv (fun x =>
              RadialPower.parameterPower ((1 / (κ + p.1)) * t ^ 2)
                ((sol.complexPotentialDataU hs).base r +
                  weightedProfileReal (sol.complexPotentialDataU hs)
                    ((y (t, x)).1) r)) 0) 0) := by
      funext r
      apply congrArg (fun f : ℝ → ℝ => (1 / 2 : ℝ) * iteratedDeriv 2 f 0)
      funext t
      change
        deriv (fun τ =>
          RadialPower.parameterPower ((t / Real.sqrt (κ + p.1)) ^ 2)
            ((sol.complexPotentialDataU hs).base r +
              weightedProfileReal (sol.complexPotentialDataU hs)
                ((sol.ratioSquaredBranch hs (κ + p.1) (t, τ)).1) r)) p.2 =
        deriv (fun x =>
          RadialPower.parameterPower ((1 / (κ + p.1)) * t ^ 2)
            ((sol.complexPotentialDataU hs).base r +
              weightedProfileReal (sol.complexPotentialDataU hs)
                ((sol.ratioSquaredBranch hs (κ + p.1) (t, p.2 + x)).1) r)) 0
      rw [hpower t]
      have hh := deriv_comp_const_add
        (fun τ : ℝ =>
          RadialPower.parameterPower ((1 / (κ + p.1)) * t ^ 2)
            ((sol.complexPotentialDataU hs).base r +
              weightedProfileReal (sol.complexPotentialDataU hs)
                ((sol.ratioSquaredBranch hs (κ + p.1) (t, τ)).1) r))
        p.2 (0 : ℝ)
      simpa only [add_zero] using hh.symm
    rw [heq]
    exact hU

end RadialShooting

#print axioms RadialShooting.Solution.centeredRatioCentralSourceCoefficients_continuous_eventually
