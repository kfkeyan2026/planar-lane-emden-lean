import FiniteExpansionCentralMomentExpansion
import FiniteExpansionJointRatioTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem parameter_even_sqrt_hasDerivWithinAt {F : ℝ×P → E}
    (hf : ContDiffAt ℝ 4 F 0)
    (he : (fun z : ℝ×P => F (-z.1,z.2)) =ᶠ[𝓝 0] F) :
    ∀ᶠ p in 𝓝 (0:P), HasDerivWithinAt (fun ρ => F (Real.sqrt ρ,p))
      ((1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,p)) 0) (Ici 0) 0 := by
  have ht : Tendsto (fun p : P => ((0:ℝ),p)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually (hf.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr he)] with p hp hep
  have hc : ContDiffAt ℝ 4 (fun t => F (t,p)) 0 := hp.comp
    (f := fun t : ℝ => (t,p)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hline : Tendsto (fun t : ℝ => (t,p)) (𝓝 0) (𝓝 (0,p)) :=
    continuousAt_id.prodMk continuousAt_const
  exact locally_even_sqrt_hasDerivWithinAt hc (hline.eventually hep)

/-- A common physical reciprocal-exponent range for every nearby ratio.
This is obtained from the independent two-exponent identification. -/
theorem ratioMoments_match_power_family_uniform
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ b < κ₀ ∧
      ∀ κ : ℝ, |κ-κ₀| ≤ b → ∀ ρ τ : ℝ,
        0 < ρ → ρ ≤ δ → |τ| ≤ δ →
        ∀ a : PowerSolution (1/ρ) (κ/ρ) (s+τ),
        (family s).ratioBranchMoments hs κ (Real.sqrt ρ,τ)=a.momentTuple := by
  obtain ⟨δ,hδ,hmatch⟩ := squaredBranchMoments_match_power_family family hs
  refine ⟨min δ ((κ₀/2)*δ),κ₀/2,lt_min hδ (mul_pos (half_pos hκ₀) hδ),
    half_pos hκ₀,by linarith,?_⟩
  intro κ hk ρ τ hρ hρδ hτ a
  have hkl : κ₀/2 ≤ κ := by have := (abs_le.mp hk).1; linarith
  have hκ : 0 < κ := (half_pos hκ₀).trans_le hkl
  have hqδ : 1/(κ/ρ) ≤ δ := by
    rw [one_div_div]
    apply (div_le_iff₀ hκ).mpr
    exact (hρδ.trans (min_le_right _ _)).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hkl hδ.le)
  have hh := hmatch (1/ρ) (κ/ρ) (s+τ) (one_div_pos.mpr hρ) (div_pos hκ hρ)
    (by simpa using hρδ.trans (min_le_left _ _)) hqδ
    (by simpa only [add_sub_cancel_left] using hτ.trans (min_le_left _ _)) a
  have hroot : Real.sqrt (1/(κ/ρ))=Real.sqrt ρ/Real.sqrt κ := by
    rw [one_div_div,Real.sqrt_div hρ.le]
  simpa only [one_div_one_div,hroot,add_sub_cancel_left,
    Solution.ratioBranchMoments,PowerSolution.momentTuple] using hh

end RadialPower

#print axioms RadialPower.parameter_even_sqrt_hasDerivWithinAt
#print axioms RadialPower.ratioMoments_match_power_family_uniform
