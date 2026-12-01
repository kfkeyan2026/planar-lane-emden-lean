import FiniteExpansionCoefficientSources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem ComplexPotentialData.weightedProfile_eq_neg_potential (d : ComplexPotentialData)
    {y : LogProfileSpace} {Z : ℝ → ℝ} (hZ : ContinuousOn Z (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (he : y+d.banachPotential (fun r => (Z r:ℂ))=0) {r : ℝ} (hr : 0 ≤ r) :
    weightedProfileReal d y r= -evenPotential Z r := by
  let R : Ici (0:ℝ) := ⟨r,hr⟩
  have hh := congrArg (fun v : LogProfileSpace => (v R).re) he
  change (y R).re+(d.banachPotential (fun r => (Z r:ℂ)) R).re=0 at hh
  have hi' : IntegrableOn (fun r => radialSourceWeight r*‖(Z r:ℂ)‖) (Ioi 0) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hi
  have hc : ContinuousOn (fun r : ℝ => (Z r:ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn hZ
  have hp := congrArg Complex.re (d.banachPotential_apply (f := fun r => (Z r:ℂ)) hc hi' R)
  rw [complexEvenPotential_ofReal,Complex.div_ofReal_re,Complex.ofReal_re] at hp
  rw [hp] at hh
  have hw := (globalLogWeight_pos d.B hr).ne'
  have hh' := (div_eq_iff hw).mp (show evenPotential Z r/globalLogWeight d.B r= -(y ⟨r,hr⟩).re by linarith)
  rw [weightedProfileReal,profileExtend_apply y hr]
  nlinarith only [hh']

theorem Solution.ratioCoefficient_potential_identities {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∀ r ≥ 0,
      weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioBranchCoefficient hs κ).1 r=
        -evenPotential (sol.coefficientSourceV hs κ) r ∧
      weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioBranchCoefficient hs κ).2 r=
        -evenPotential (sol.coefficientSourceU hs κ) r := by
  have hc := sol.coefficientSources_continuous hs κ
  have hi := sol.coefficientSources_integrable hs κ
  have he := sol.ratioBranchCoefficient_equations hs hκ
  intro r hr
  exact ⟨(sol.complexPotentialDataV hs).weightedProfile_eq_neg_potential hc.1 hi.1 he.1 hr,
    (sol.complexPotentialDataU hs).weightedProfile_eq_neg_potential hc.2 hi.2 he.2 hr⟩

/-- Construct the original regular first-corrector IVP from the actual
parameter coefficient, then invoke genuine ODE uniqueness. -/
theorem Solution.ratioCoefficient_forced_solution {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ L : ForcedLinearSolution sol (correctorForcingX sol) (correctorForcingY sol κ),
      ∀ r ≥ 0,
        weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioBranchCoefficient hs κ).1 r=L.X r ∧
        weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioBranchCoefficient hs κ).2 r=L.Y r := by
  let X := fun r => -evenPotential (sol.coefficientSourceV hs κ) r
  let Y := fun r => -evenPotential (sol.coefficientSourceU hs κ) r
  let dX := fun r => -evenPotentialSlope (sol.coefficientSourceV hs κ) r
  let dY := fun r => -evenPotentialSlope (sol.coefficientSourceU hs κ) r
  have hc := sol.coefficientSources_continuous hs κ
  have heX := (regularEquation_evenPotential hc.1).neg
  have heY := (regularEquation_evenPotential hc.2).neg
  have hid := sol.ratioCoefficient_potential_identities hs hκ
  refine ⟨⟨X,Y,dX,dY,?_,?_,?_,?_,?_,?_⟩,hid⟩
  · apply heX.replace_source ((correctorForcingX_continuous sol).sub
      ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul heY.continuous))
    intro r hr
    change -(sol.coefficientSourceV hs κ r)=correctorForcingX sol r-Real.exp (sol.v r)*Y r
    dsimp only [Y]
    rw [←(hid r hr).2]
    dsimp [Solution.coefficientSourceV,correctorForcingX]
    ring
  · apply heY.replace_source ((correctorForcingY_continuous sol κ).sub
      ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul heX.continuous))
    intro r hr
    change -(sol.coefficientSourceU hs κ r)=correctorForcingY sol κ r-Real.exp (sol.u r)*X r
    dsimp only [X]
    rw [←(hid r hr).1]
    dsimp [Solution.coefficientSourceU,correctorForcingY]
    ring
  · simp [X,evenPotential_initial]
  · simp [Y,evenPotential_initial]
  · simp [dX,evenPotentialSlope_initial]
  · simp [dY,evenPotentialSlope_initial]

theorem Solution.ratioBranchCoefficient_eq_firstCorrector {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∀ r ≥ 0,
      weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioBranchCoefficient hs κ).1 r=
        (firstCorrector sol hs κ).X r ∧
      weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioBranchCoefficient hs κ).2 r=
        (firstCorrector sol hs κ).Y r := by
  obtain ⟨L,hL⟩ := sol.ratioCoefficient_forced_solution hs hκ
  intro r hr
  have hu := firstCorrector_unique sol hs κ L r hr
  exact ⟨(hL r hr).1.trans hu.1,(hL r hr).2.trans hu.2.1⟩

end RadialShooting

#print axioms RadialShooting.Solution.ratioCoefficient_forced_solution
#print axioms RadialShooting.Solution.ratioBranchCoefficient_eq_firstCorrector
