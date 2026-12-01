import RadialVolterraReconstruction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

lemma RegularEquation.const_add {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (c : ℝ) :
    RegularEquation (fun r => c+w r) dw f where
  continuous := continuousOn_const.add h.continuous
  continuous_slope := h.continuous_slope
  continuous_source := h.continuous_source
  derivative := fun r hr => (h.derivative r hr).const_add c
  equation := h.equation

lemma RegularEquation.congr_source {w dw f g : ℝ → ℝ}
    (h : RegularEquation w dw f) (he : ∀ r ≥ 0, g r = f r) :
    RegularEquation w dw g where
  continuous := h.continuous
  continuous_slope := h.continuous_slope
  continuous_source := h.continuous_source.congr he
  derivative := h.derivative
  equation := by intro r hr; rw [he r hr.le]; exact h.equation r hr

theorem parameter_center_values (family : ∀ s : ℝ, Solution s) (s : ℝ) :
    parameterP family s 0 = 1 ∧ parameterQ family s 0 = 0 := by
  have hu : (fun a => (family a).u 0) = id := funext (fun a => (family a).initial_u)
  have hv : (fun a => (family a).v 0) = (fun _ : ℝ => 0) := funext (fun a => (family a).initial_v)
  simp [parameterP,parameterQ,hu,hv]

/-- Construct an actual regular linearized solution from the nonlinear
shooting family. The prior difference-quotient construction supplies the
continuous sources. Even Volterra potentials provide correct center data.
No linearized solution or parameter differentiability is supplied as input. -/
def actualLinearizedSolution (family : ∀ s : ℝ, Solution s) (s : ℝ) :
    LinearizedSolution (family s) := by
  let f := fun r => Real.exp ((family s).v r)*parameterQ family s r
  let g := fun r => Real.exp ((family s).u r)*parameterP family s r
  let P := fun r => 1+evenPotential f r
  let Q := evenPotential g
  have hc := parameter_derivatives_continuous family s
  have hf : ContinuousOn f (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (family s).equation_v.continuous).mul hc.2
  have hg : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (family s).equation_u.continuous).mul hc.1
  have hPeq (r : ℝ) (hr : 0 ≤ r) : P r = parameterP family s r := by
    by_cases hz : r=0
    · subst r
      simpa [P,evenPotential,radialPotential] using (parameter_center_values family s).1.symm
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    dsimp [P,evenPotential]
    rw [abs_of_nonneg hr,potential_volterra hf hrp]
    exact (parameter_volterra family s hrp).1.symm
  have hQeq (r : ℝ) (hr : 0 ≤ r) : Q r = parameterQ family s r := by
    by_cases hz : r=0
    · subst r
      simpa [Q,evenPotential,radialPotential] using (parameter_center_values family s).2.symm
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    dsimp [Q,evenPotential]
    rw [abs_of_nonneg hr,potential_volterra hg hrp]
    exact (parameter_volterra family s hrp).2.symm
  refine { P := P
           Q := Q
           dP := evenPotentialSlope f
           dQ := evenPotentialSlope g
           equation_P := ?_
           equation_Q := ?_
           initial_P := ?_
           initial_Q := ?_
           initial_dP := ?_
           initial_dQ := ?_ }
  · exact ((regularEquation_evenPotential hf).const_add 1).congr_source
      (fun r hr => by rw [hQeq r hr])
  · exact (regularEquation_evenPotential hg).congr_source
      (fun r hr => by rw [hPeq r hr])
  · simp [P,evenPotential,radialPotential]
  · simp [Q,evenPotential,radialPotential]
  · simp [evenPotentialSlope]
  · simp [evenPotentialSlope]

/-- The entire parameter-variation conclusion of lem:sc-ordering for any
actual nonlinear shooting family. Family existence is an explicit prerequisite;
the linearized solution, its center regularity and parameter identification
are all constructed and proved here. -/
theorem actual_parameter_variation (family : ∀ s : ℝ, Solution s) (s : ℝ) :
    ∃ L : LinearizedSolution (family s),
      (∀ r ≥ 0, HasDerivAt (fun a => (family a).u r) (L.P r) s ∧
        HasDerivAt (fun a => (family a).v r) (-L.Q r) s) ∧
      StrictMonoOn L.P (Ici 0) ∧ StrictMonoOn L.Q (Ici 0) ∧
      (∀ r > 0, 1 < L.P r ∧ 0 < L.Q r ∧ 0 < deriv L.P r ∧ 0 < deriv L.Q r) ∧
      (∀ R > 0, 0 < R*deriv L.P R ∧ 0 < R*deriv L.Q R ∧
        ∀ r ≥ R, L.P R+R*deriv L.P R*Real.log (r/R) ≤ L.P r ∧
          L.Q R+R*deriv L.Q R*Real.log (r/R) ≤ L.Q r) := by
  let L := actualLinearizedSolution family s
  exact ⟨L,fun r hr => parameter_derivative_identification family L hr,
    L.strict.1,L.strict.2.1,L.strict.2.2,
    fun R hR => L.logarithmic_growth hR⟩

/-- All nonlinear and parameter-variation assertions of manuscript Lemma 2.3,
conditional only on the actual solution family introduced before that lemma.
This statement does NOT prove that such a global family exists. -/
theorem manuscript_sc_ordering (family : ∀ s : ℝ, Solution s) :
    (∀ s₁ s₂ : ℝ, s₁ < s₂ →
      (∀ r > 0, s₂-s₁ < (family s₂).u r-(family s₁).u r ∧
        0 < (family s₁).v r-(family s₂).v r) ∧
      StrictMonoOn (fun r => (family s₂).u r-(family s₁).u r) (Ici 0) ∧
      StrictMonoOn (fun r => (family s₁).v r-(family s₂).v r) (Ici 0)) ∧
    (∀ s : ℝ, ∃ L : LinearizedSolution (family s),
      (∀ r ≥ 0, HasDerivAt (fun a => (family a).u r) (L.P r) s ∧
        HasDerivAt (fun a => (family a).v r) (-L.Q r) s) ∧
      StrictMonoOn L.P (Ici 0) ∧ StrictMonoOn L.Q (Ici 0) ∧
      (∀ r > 0, 1 < L.P r ∧ 0 < L.Q r ∧ 0 < deriv L.P r ∧ 0 < deriv L.Q r) ∧
      (∀ R > 0, 0 < R*deriv L.P R ∧ 0 < R*deriv L.Q R ∧
        ∀ r ≥ R, L.P R+R*deriv L.P R*Real.log (r/R) ≤ L.P r ∧
          L.Q R+R*deriv L.Q R*Real.log (r/R) ≤ L.Q r)) := by
  constructor
  · intro s₁ s₂ hs
    have ho := solution_ordering (family s₁) (family s₂) hs
    exact ho
  · exact actual_parameter_variation family

end RadialShooting

#print axioms RadialShooting.actualLinearizedSolution
#print axioms RadialShooting.actual_parameter_variation
#print axioms RadialShooting.manuscript_sc_ordering
