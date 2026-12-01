import RadialForcedLinearProfiles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- A genuine regular inhomogeneous linearization, with no integral
identity or existence conclusion built into its hypotheses. -/
structure ForcedLinearSolution {s : ℝ} (sol : Solution s) (f g : ℝ → ℝ) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  dX : ℝ → ℝ
  dY : ℝ → ℝ
  equation_X : RegularEquation X dX (fun r => f r-Real.exp (sol.v r)*Y r)
  equation_Y : RegularEquation Y dY (fun r => g r-Real.exp (sol.u r)*X r)
  initial_X : X 0=0
  initial_Y : Y 0=0
  initial_dX : dX 0=0
  initial_dY : dY 0=0

theorem forced_linear_profile_exists {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0)) :
    ∃ y : ComplexProfilePair, ∀ r ≥ 0,
      weightedProfileReal (sol.complexPotentialDataU hs) y.1 r =
        evenPotential f r-evenPotential
          (fun t => Real.exp (sol.v t)*weightedProfileReal (sol.complexPotentialDataV hs) y.2 t) r ∧
      weightedProfileReal (sol.complexPotentialDataV hs) y.2 r =
        evenPotential g r-evenPotential
          (fun t => Real.exp (sol.u t)*weightedProfileReal (sol.complexPotentialDataU hs) y.1 t) r := by
  let dU := sol.complexPotentialDataU hs
  let dV := sol.complexPotentialDataV hs
  let F : LogProfileSpace := complexPotentialBCF sol.sourceMajorant (fun t => (f t:ℂ))
    sol.sourceMajorant_continuous (fun r _ => sol.sourceMajorant_nonneg r)
    (sol.sourceMajorant_integrable hs) (Complex.continuous_ofReal.comp_continuousOn hf)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hfi)
  let G : LogProfileSpace := complexPotentialBCF sol.sourceMajorant (fun t => (g t:ℂ))
    sol.sourceMajorant_continuous (fun r _ => sol.sourceMajorant_nonneg r)
    (sol.sourceMajorant_integrable hs) (Complex.continuous_ofReal.comp_continuousOn hg)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hgi)
  obtain ⟨e,he⟩ := sol.actual_complex_linearization_invertible hs
  let y := e.symm (F,G)
  have hy : (1-negativeOffDiagonal (dU.derivativeCandidate 0) (dV.derivativeCandidate 0)) y=(F,G) := by
    rw [← he]
    exact e.apply_symm_apply (F,G)
  refine ⟨y,?_⟩
  intro r hr
  have hu := congrArg (fun z : ComplexProfilePair => (z.1 ⟨r,hr⟩).re) hy
  have hv := congrArg (fun z : ComplexProfilePair => (z.2 ⟨r,hr⟩).re) hy
  change (y.1 ⟨r,hr⟩-(-(dV.derivativeCandidate 0 y.2) ⟨r,hr⟩)).re=(F ⟨r,hr⟩).re at hu
  change (y.2 ⟨r,hr⟩-(-(dU.derivativeCandidate 0 y.1) ⟨r,hr⟩)).re=(G ⟨r,hr⟩).re at hv
  rw [sub_neg_eq_add,Complex.add_re,dV.linear_zero_real] at hu
  rw [sub_neg_eq_add,Complex.add_re,dU.linear_zero_real] at hv
  have hF : (F ⟨r,hr⟩).re=evenPotential f r/globalLogWeight sol.sourceMajorant r :=
    complexPotentialBCF_real _ _ _ _ _ hf hfi _
  have hG : (G ⟨r,hr⟩).re=evenPotential g r/globalLogWeight sol.sourceMajorant r :=
    complexPotentialBCF_real _ _ _ _ _ hg hgi _
  rw [hF] at hu
  rw [hG] at hv
  have hw := (globalLogWeight_pos sol.sourceMajorant hr).ne'
  change (y.1 ⟨r,hr⟩).re+evenPotential
    (fun t => Real.exp (sol.v t)*weightedProfileReal dV y.2 t) r/globalLogWeight sol.sourceMajorant r=
      evenPotential f r/globalLogWeight sol.sourceMajorant r at hu
  change (y.2 ⟨r,hr⟩).re+evenPotential
    (fun t => Real.exp (sol.u t)*weightedProfileReal dU y.1 t) r/globalLogWeight sol.sourceMajorant r=
      evenPotential g r/globalLogWeight sol.sourceMajorant r at hv
  field_simp at hu hv
  constructor
  · change globalLogWeight sol.sourceMajorant r*(profileExtend y.1 r).re =
      evenPotential f r-evenPotential (fun t => Real.exp (sol.v t)*weightedProfileReal dV y.2 t) r
    rw [profileExtend_apply y.1 hr]
    nlinarith only [hu]
  · change globalLogWeight sol.sourceMajorant r*(profileExtend y.2 r).re =
      evenPotential g r-evenPotential (fun t => Real.exp (sol.u t)*weightedProfileReal dU y.1 t) r
    rw [profileExtend_apply y.2 hr]
    nlinarith only [hv]

theorem forced_linear_solution_with_profile {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0)) :
    ∃ y : ComplexProfilePair, ∃ L : ForcedLinearSolution sol f g, ∀ r ≥ 0,
      L.X r=weightedProfileReal (sol.complexPotentialDataU hs) y.1 r ∧
      L.Y r=weightedProfileReal (sol.complexPotentialDataV hs) y.2 r := by
  obtain ⟨y,hy⟩ := forced_linear_profile_exists sol hs f g hf hg hfi hgi
  let U := weightedProfileReal (sol.complexPotentialDataU hs) y.1
  let V := weightedProfileReal (sol.complexPotentialDataV hs) y.2
  let a := fun r => Real.exp (sol.v r)*V r
  let b := fun r => Real.exp (sol.u r)*U r
  have hac : ContinuousOn a (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul
      (weightedProfileReal_continuous _ _)
  have hbc : ContinuousOn b (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul
      (weightedProfileReal_continuous _ _)
  let X := fun r => evenPotential f r-evenPotential a r
  let Y := fun r => evenPotential g r-evenPotential b r
  let dX := fun r => evenPotentialSlope f r-evenPotentialSlope a r
  let dY := fun r => evenPotentialSlope g r-evenPotentialSlope b r
  have heX : RegularEquation X dX (fun r => f r-a r) :=
    (regularEquation_evenPotential hf).sub (regularEquation_evenPotential hac)
  have heY : RegularEquation Y dY (fun r => g r-b r) :=
    (regularEquation_evenPotential hg).sub (regularEquation_evenPotential hbc)
  refine ⟨y,⟨X,Y,dX,dY,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · apply heX.replace_source (hf.sub ((Real.continuous_exp.comp_continuousOn
      sol.equation_v.continuous).mul heY.continuous))
    intro r hr
    change f r-Real.exp (sol.v r)*V r=f r-Real.exp (sol.v r)*Y r
    rw [show V r=Y r from (hy r hr).2]
  · apply heY.replace_source (hg.sub ((Real.continuous_exp.comp_continuousOn
      sol.equation_u.continuous).mul heX.continuous))
    intro r hr
    change g r-Real.exp (sol.u r)*U r=g r-Real.exp (sol.u r)*X r
    rw [show U r=X r from (hy r hr).1]
  · simp [X,evenPotential_initial]
  · simp [Y,evenPotential_initial]
  · simp [dX,evenPotentialSlope_initial]
  · simp [dY,evenPotentialSlope_initial]
  · intro r hr
    exact ⟨(hy r hr).1.symm,(hy r hr).2.symm⟩

theorem forced_linear_solution_exists {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0)) :
    Nonempty (ForcedLinearSolution sol f g) := by
  obtain ⟨_,L,_⟩ := forced_linear_solution_with_profile sol hs f g hf hg hfi hgi
  exact ⟨L⟩

end RadialShooting

#print axioms RadialShooting.forced_linear_profile_exists
#print axioms RadialShooting.forced_linear_solution_exists
