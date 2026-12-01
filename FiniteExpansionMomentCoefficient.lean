import FiniteExpansionMomentSecondVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem half_second_deriv_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    (1/2:ℝ) • iteratedDeriv 2 (fun t => (f t,g t)) 0=
      ((1/2:ℝ) • iteratedDeriv 2 f 0,(1/2:ℝ) • iteratedDeriv 2 g 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_prodMk hf hg le_rfl]
  rfl

end RadialPower

namespace RadialShooting

theorem Solution.ratioMomentCoefficient_eq_integrals {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    sol.ratioMomentCoefficient hs κ=
      ((∫ r in Ioi 0,r*sol.coefficientSourceV hs κ r,
        ∫ r in Ioi 0,r*sol.coefficientSourceU hs κ r),
       (∫ r in Ioi 0,r*Real.log r*sol.coefficientSourceV hs κ r,
        ∫ r in Ioi 0,r*Real.log r*sol.coefficientSourceU hs κ r)) := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  have hmv := (sol.complexPotentialDataV hs).squaredMoments_half_second_deriv hK hV hη₀ hupperV
    (sol.ratioPotentialCurves_contDiffAt hs κ 2).1 (sol.ratioPotentialCurves_zero hs κ).1
    (fun r (_ : 0 < r) => sol.ratioSourceV_half_second_deriv hs κ r)
  have hmu := (sol.complexPotentialDataU hs).squaredMoments_half_second_deriv hK hU hη₀ hupperU
    (sol.ratioPotentialCurves_contDiffAt hs κ 2).2 (sol.ratioPotentialCurves_zero hs κ).2
    (fun r (_ : 0 < r) => sol.ratioSourceU_half_second_deriv hs hκ r)
  have hc : ContDiffAt ℝ 2 (fun t => sol.ratioBranchMoments hs κ (t,0)) 0 :=
    (sol.ratioBranchMoments_contDiffAt hs 2 κ).comp
      (f := fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  change ContDiffAt ℝ 2 (fun t =>
    (((sol.complexPotentialDataV hs).squaredMass (sol.ratioPotentialCurveV hs κ t),
      (sol.complexPotentialDataU hs).squaredMass (sol.ratioPotentialCurveU hs κ t)),
     ((sol.complexPotentialDataV hs).squaredLogMoment (sol.ratioPotentialCurveV hs κ t),
      (sol.complexPotentialDataU hs).squaredLogMoment (sol.ratioPotentialCurveU hs κ t)))) 0 at hc
  change (1/2:ℝ) • iteratedDeriv 2 (fun t =>
    (((sol.complexPotentialDataV hs).squaredMass (sol.ratioPotentialCurveV hs κ t),
      (sol.complexPotentialDataU hs).squaredMass (sol.ratioPotentialCurveU hs κ t)),
     ((sol.complexPotentialDataV hs).squaredLogMoment (sol.ratioPotentialCurveV hs κ t),
      (sol.complexPotentialDataU hs).squaredLogMoment (sol.ratioPotentialCurveU hs κ t)))) 0=_
  rw [RadialPower.half_second_deriv_prod hc.fst hc.snd,
    RadialPower.half_second_deriv_prod hc.fst.fst hc.fst.snd,
    RadialPower.half_second_deriv_prod hc.snd.fst hc.snd.snd]
  simp only [smul_eq_mul]
  exact Prod.ext (Prod.ext hmv.1 hmu.1) (Prod.ext hmv.2 hmu.2)

/-- The actual Taylor coefficient of each of the four true observables is
the integral of the paper's independently constructed first corrector. -/
theorem Solution.ratioMomentCoefficient_eq_firstCorrector_integrals {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    sol.ratioMomentCoefficient hs κ=
      ((∫ r in Ioi 0,r*(Real.exp (sol.v r)*((firstCorrector sol hs κ).Y r-sol.v r^2/2)),
        ∫ r in Ioi 0,r*(Real.exp (sol.u r)*((firstCorrector sol hs κ).X r-sol.u r^2/(2*κ)))),
       (∫ r in Ioi 0,r*Real.log r*(Real.exp (sol.v r)*((firstCorrector sol hs κ).Y r-sol.v r^2/2)),
        ∫ r in Ioi 0,r*Real.log r*(Real.exp (sol.u r)*((firstCorrector sol hs κ).X r-sol.u r^2/(2*κ))))) := by
  rw [sol.ratioMomentCoefficient_eq_integrals hs hκ]
  apply Prod.ext <;> apply Prod.ext
  all_goals
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only [Solution.coefficientSourceV,Solution.coefficientSourceU]
    first
    | rw [(sol.ratioBranchCoefficient_eq_firstCorrector hs hκ r hr.le).1]
    | rw [(sol.ratioBranchCoefficient_eq_firstCorrector hs hκ r hr.le).2]

end RadialShooting

#print axioms RadialPower.half_second_deriv_prod
#print axioms RadialShooting.Solution.ratioMomentCoefficient_eq_integrals
#print axioms RadialShooting.Solution.ratioMomentCoefficient_eq_firstCorrector_integrals
