import RadialGlobalExistence

set_option autoImplicit false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- The manuscript's global regular initial-value problem is inhabited for
every real central value, with uniqueness on its stated half-line domain. -/
theorem global_existence_uniqueness (s : ℝ) :
    ∃ sol : Solution s, ∀ other : Solution s, ∀ r ≥ 0,
      sol.u r = other.u r ∧ sol.v r = other.v r :=
  ⟨globalSolution s, fun other => solution_unique (globalSolution s) other⟩

/-- The constructed family solves the displayed classical second-order
equations and all four prescribed central initial conditions. -/
theorem global_classical_ivp (s : ℝ) :
    (∀ r > 0,
      deriv (deriv (globalSolution s).u) r + deriv (globalSolution s).u r/r +
        Real.exp ((globalSolution s).v r) = 0 ∧
      deriv (deriv (globalSolution s).v) r + deriv (globalSolution s).v r/r +
        Real.exp ((globalSolution s).u r) = 0) ∧
    (globalSolution s).u 0 = s ∧ (globalSolution s).v 0 = 0 ∧
    deriv (globalSolution s).u 0 = 0 ∧ deriv (globalSolution s).v 0 = 0 := by
  refine ⟨?_, (globalSolution s).initial_u, (globalSolution s).initial_v, ?_, ?_⟩
  · intro r hr
    have hu := (globalSolution s).equation_u.classical_equation hr
    have hv := (globalSolution s).equation_v.classical_equation hr
    constructor <;> linarith
  · exact ((globalSolution s).equation_u.derivative 0 le_rfl).deriv.trans
      (globalSolution s).initial_du
  · exact ((globalSolution s).equation_v.derivative 0 le_rfl).deriv.trans
      (globalSolution s).initial_dv

/-- Unconditional full Lemma 2.3: the nonlinear global family is constructed,
and the true parameter derivatives and their linearized solution are derived.
No solution family, parameter derivative, or linearized solution is an input. -/
theorem global_manuscript_sc_ordering :
    (∀ s₁ s₂ : ℝ, s₁ < s₂ →
      (∀ r > 0, s₂-s₁ < (globalSolution s₂).u r-(globalSolution s₁).u r ∧
        0 < (globalSolution s₁).v r-(globalSolution s₂).v r) ∧
      StrictMonoOn (fun r => (globalSolution s₂).u r-(globalSolution s₁).u r) (Ici 0) ∧
      StrictMonoOn (fun r => (globalSolution s₁).v r-(globalSolution s₂).v r) (Ici 0)) ∧
    (∀ s : ℝ, ∃ L : LinearizedSolution (globalSolution s),
      (∀ r ≥ 0, HasDerivAt (fun a => (globalSolution a).u r) (L.P r) s ∧
        HasDerivAt (fun a => (globalSolution a).v r) (-L.Q r) s) ∧
      StrictMonoOn L.P (Ici 0) ∧ StrictMonoOn L.Q (Ici 0) ∧
      (∀ r > 0, 1 < L.P r ∧ 0 < L.Q r ∧ 0 < deriv L.P r ∧ 0 < deriv L.Q r) ∧
      (∀ R > 0, 0 < R*deriv L.P R ∧ 0 < R*deriv L.Q R ∧
        ∀ r ≥ R, L.P R+R*deriv L.P R*Real.log (r/R) ≤ L.P r ∧
          L.Q R+R*deriv L.Q R*Real.log (r/R) ≤ L.Q r)) :=
  manuscript_sc_ordering globalSolution

end RadialShooting

#print axioms RadialShooting.global_existence_uniqueness
#print axioms RadialShooting.global_classical_ivp
#print axioms RadialShooting.global_manuscript_sc_ordering
