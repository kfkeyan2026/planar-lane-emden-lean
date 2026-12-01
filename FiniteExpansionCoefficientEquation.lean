import FiniteExpansionPotentialSecondVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem half_second_deriv_of_local_equation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {c : E} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (he : (fun t => f t+g t-c) =ᶠ[𝓝 0] (fun _ => 0)) :
    (1/2:ℝ) • iteratedDeriv 2 f 0+(1/2:ℝ) • iteratedDeriv 2 g 0=0 := by
  have hh := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_sub (hf.add hg) contDiffAt_const,
    iteratedDeriv_fun_add hf hg] at hh
  simp only [iteratedDeriv_const,OfNat.ofNat_ne_zero,ite_false,sub_zero] at hh
  rw [←smul_add,hh,smul_zero]

theorem iteratedDeriv_linear_local
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (n : ℕ) {f : ℝ → E} (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun t => A (f t)) 0=A (iteratedDeriv n f 0) := by
  change (iteratedFDeriv ℝ n (A ∘ f) 0) (fun _ => (1:ℝ)) = _
  rw [A.iteratedFDeriv_comp_left hf le_rfl]
  rfl

end RadialPower

namespace RadialShooting

theorem Solution.ratioBranch_potential_equations {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      (sol.ratioSquaredBranch hs κ (t,0)).1+
          (sol.complexPotentialDataV hs).squaredPotential (sol.ratioPotentialCurveV hs κ t)-
          (sol.complexPotentialDataV hs).squaredPotential 0=0 ∧
      (sol.ratioSquaredBranch hs κ (t,0)).2+
          (sol.complexPotentialDataU hs).squaredPotential (sol.ratioPotentialCurveU hs κ t)-
          (sol.complexPotentialDataU hs).squaredPotential 0=0 := by
  have ht : Tendsto (fun t : ℝ => ((t,t/Real.sqrt κ),(0:ℝ))) (𝓝 0)
      (𝓝 (0:SquaredBranchParameter)) := by
    have hc : Continuous (fun t : ℝ => ((t,t/Real.sqrt κ),(0:ℝ))) :=
      (continuous_id.prodMk (continuous_id.div_const _)).prodMk continuous_const
    convert! hc.tendsto 0 using 1
    simp only [zero_div]
    rfl
  filter_upwards [ht.eventually (sol.squaredBranch_equation hs)] with t he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  constructor
  · convert! h1 using 1
    simp only [squaredImplicitEquation,Solution.ratioSquaredBranch,Solution.ratioPotentialCurveV,
      zero_smul,sub_zero]
  · convert! h2 using 1

theorem Solution.ratioBranchCoefficient_equations {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    (sol.ratioBranchCoefficient hs κ).1+
      (sol.complexPotentialDataV hs).banachPotential (fun r =>
        ((Real.exp (sol.v r)*(weightedProfileReal (sol.complexPotentialDataV hs)
          (sol.ratioBranchCoefficient hs κ).2 r-sol.v r^2/2):ℝ):ℂ))=0 ∧
    (sol.ratioBranchCoefficient hs κ).2+
      (sol.complexPotentialDataU hs).banachPotential (fun r =>
        ((Real.exp (sol.u r)*(weightedProfileReal (sol.complexPotentialDataU hs)
          (sol.ratioBranchCoefficient hs κ).1 r-sol.u r^2/(2*κ)):ℝ):ℂ))=0 := by
  have hcurve := sol.ratioSignedCurve_contDiffAt hs κ 2
  have hpot := sol.actual_squaredPotentials_contDiffAt hs 2
  have hΓ := sol.ratioPotentialCurves_contDiffAt hs κ 2
  have hΓ0 := sol.ratioPotentialCurves_zero hs κ
  have hpV : ContDiffAt ℝ 2 (fun t => (sol.complexPotentialDataV hs).squaredPotential
      (sol.ratioPotentialCurveV hs κ t)) 0 := by
    have hc : ContDiffAt ℝ 2 (sol.complexPotentialDataV hs).squaredPotential
        (sol.ratioPotentialCurveV hs κ 0) := by rw [hΓ0.1]; exact hpot.2
    exact hc.comp 0 hΓ.1
  have hpU : ContDiffAt ℝ 2 (fun t => (sol.complexPotentialDataU hs).squaredPotential
      (sol.ratioPotentialCurveU hs κ t)) 0 := by
    have hc : ContDiffAt ℝ 2 (sol.complexPotentialDataU hs).squaredPotential
        (sol.ratioPotentialCurveU hs κ 0) := by rw [hΓ0.2]; exact hpot.1
    exact hc.comp 0 hΓ.2
  have hE := sol.ratioBranch_potential_equations hs κ
  have hu := RadialPower.half_second_deriv_of_local_equation hcurve.fst hpV (hE.mono (fun _ h => h.1))
  have hv := RadialPower.half_second_deriv_of_local_equation hcurve.snd hpU (hE.mono (fun _ h => h.2))
  rw [sol.ratioPotentialV_half_second_deriv hs κ] at hu
  rw [sol.ratioPotentialU_half_second_deriv hs hκ] at hv
  have h1 := RadialPower.iteratedDeriv_linear_local
    (ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace) 2 hcurve
  have h2 := RadialPower.iteratedDeriv_linear_local
    (ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace) 2 hcurve
  change iteratedDeriv 2 (fun t => (sol.ratioSquaredBranch hs κ (t,0)).1) 0=
    (iteratedDeriv 2 (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0).1 at h1
  change iteratedDeriv 2 (fun t => (sol.ratioSquaredBranch hs κ (t,0)).2) 0=
    (iteratedDeriv 2 (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0).2 at h2
  rw [h1] at hu
  rw [h2] at hv
  exact ⟨hu,hv⟩

end RadialShooting

#print axioms RadialShooting.Solution.ratioBranchCoefficient_equations
