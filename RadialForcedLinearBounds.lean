import RadialForcedLinearUniqueness
import RadialVolterraFluxBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem ForcedLinearSolution.log_growth {s : ℝ} {sol : Solution s} (hs : FiniteMass sol)
    {f g : ℝ → ℝ} (L : ForcedLinearSolution sol f g)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 0, |L.X r|+|L.Y r|≤C*radialLogWeight r := by
  obtain ⟨y,L₀,hL⟩ := forced_linear_solution_with_profile sol hs f g hf hg hfi hgi
  let M := Real.exp (2*(∫ t in Ioi 0,radialSourceWeight t*radialLogWeight t*sol.sourceMajorant t))
  have hM : 0 < M := Real.exp_pos _
  refine ⟨M*(‖y.1‖+‖y.2‖)+1,by positivity,?_⟩
  intro r hr
  have hu := weightedProfileReal_bound (sol.complexPotentialDataU hs) y.1 hr
  have hv := weightedProfileReal_bound (sol.complexPotentialDataV hs) y.2 hr
  have hw := (globalLogWeight_comparable (fun t _ => sol.sourceMajorant_nonneg t)
    (sol.sourceMajorant_integrable hs) hr).2
  have huniq := forced_linear_solution_unique L L₀ r hr
  rw [huniq.1,huniq.2,(hL r hr).1,(hL r hr).2]
  change |weightedProfileReal (sol.complexPotentialDataU hs) y.1 r|≤
    globalLogWeight sol.sourceMajorant r*‖y.1‖ at hu
  change |weightedProfileReal (sol.complexPotentialDataV hs) y.2 r|≤
    globalLogWeight sol.sourceMajorant r*‖y.2‖ at hv
  change globalLogWeight sol.sourceMajorant r≤M*radialLogWeight r at hw
  have hw' := mul_le_mul_of_nonneg_right hw (add_nonneg (norm_nonneg y.1) (norm_nonneg y.2))
  nlinarith [radialLogWeight_pos hr]

theorem ForcedLinearSolution.source_moments {s : ℝ} {sol : Solution s} (hs : FiniteMass sol)
    {f g : ℝ → ℝ} (L : ForcedLinearSolution sol f g)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0)) :
    IntegrableOn (fun r => radialSourceWeight r*|f r-Real.exp (sol.v r)*L.Y r|) (Ioi 0) ∧
    IntegrableOn (fun r => radialSourceWeight r*|g r-Real.exp (sol.u r)*L.X r|) (Ioi 0) := by
  obtain ⟨C,_,hC⟩ := L.log_growth hs hf hg hfi hgi
  have hu : ∀ r ≥ 0, ‖L.X r‖≤C*radialLogWeight r := by
    intro r hr
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg (L.Y r))).trans (hC r hr)
  have hv : ∀ r ≥ 0, ‖L.Y r‖≤C*radialLogWeight r := by
    intro r hr
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (abs_nonneg (L.X r))).trans (hC r hr)
  have hX := weighted_source_bound L.equation_X.continuous_source
    (fun t _ => sol.sourceMajorant_nonneg t) hfi (sol.sourceMajorant_integrable hs)
    (z := L.Y) (fun t _ => ?_) hv
  have hY := weighted_source_bound L.equation_Y.continuous_source
    (fun t _ => sol.sourceMajorant_nonneg t) hgi (sol.sourceMajorant_integrable hs)
    (z := L.X) (fun t _ => ?_) hu
  · simpa only [Real.norm_eq_abs] using And.intro hX.1 hY.1
  · rw [Real.norm_eq_abs,Real.norm_eq_abs]
    have h := abs_sub (g t) (Real.exp (sol.u t)*L.X t)
    rw [abs_mul,abs_of_pos (Real.exp_pos _)] at h
    dsimp [Solution.sourceMajorant]
    nlinarith [mul_nonneg (Real.exp_pos (sol.v t)).le (abs_nonneg (L.X t))]
  · rw [Real.norm_eq_abs,Real.norm_eq_abs]
    have h := abs_sub (f t) (Real.exp (sol.v t)*L.Y t)
    rw [abs_mul,abs_of_pos (Real.exp_pos _)] at h
    dsimp [Solution.sourceMajorant]
    nlinarith [mul_nonneg (Real.exp_pos (sol.u t)).le (abs_nonneg (L.Y t))]

theorem RegularEquation.log_norm_of_growth {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f)
    (hi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    {C : ℝ} (hb : ∀ r ≥ 0, |w r|≤C*radialLogWeight r) :
    radialLogNorm w ≤ C+∫ r in Ioi 0,radialSourceWeight r*|f r| := by
  have hv : ∀ r ≥ 0, ‖w r‖/radialLogWeight r≤C := by
    intro r hr
    rw [Real.norm_eq_abs]
    exact (div_le_iff₀ (radialLogWeight_pos hr)).mpr (hb r hr)
  have hd : ∀ r ≥ 0, r*‖deriv w r‖≤∫ t in Ioi 0,radialSourceWeight t*|f t| := by
    intro r hr
    apply radial_flux_norm_bound h.continuous_source (by simpa only [Real.norm_eq_abs] using hi)
      (fun t ht => ?_) hr
    change t*deriv w t=∫ x in 0..t,x*f x
    rw [← h.slope_eq_deriv ht]
    exact h.flux ht
  apply add_le_add
  · apply csSup_le (Set.Nonempty.image _ nonempty_Ici)
    rintro _ ⟨r,hr,rfl⟩
    exact hv r hr
  · apply csSup_le (Set.Nonempty.image _ nonempty_Ici)
    rintro _ ⟨r,hr,rfl⟩
    exact hd r hr

end RadialShooting

#print axioms RadialShooting.ForcedLinearSolution.log_growth
#print axioms RadialShooting.ForcedLinearSolution.source_moments
#print axioms RadialShooting.RegularEquation.log_norm_of_growth
