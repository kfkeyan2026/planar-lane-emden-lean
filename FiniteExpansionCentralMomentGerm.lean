import FiniteExpansionFiniteMomentExpansion
import FiniteExpansionShiftedCoefficient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.shiftedRatioMomentCoefficient {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ τ : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  (1/2:ℝ) • iteratedDeriv 2 (fun t => sol.ratioBranchMoments hs κ (t,τ)) 0

/-- The genuine correction integrals, with irrelevant totalization outside
the open finite-mass interval. -/
def correctorMomentFamily (family : ∀ s, Solution s) (κ σ : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) := by
  classical
  exact if hσ : σ ∈ finiteMassParameters family then
    (family σ).correctorMomentTuple hσ κ else 0

theorem Solution.ratioMoments_hasDerivWithinAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    HasDerivWithinAt (fun ρ => sol.ratioBranchMoments hs κ (Real.sqrt ρ,0))
      (sol.ratioMomentCoefficient hs κ) (Ici 0) 0 := by
  have hc : ContDiffAt ℝ 4 (fun t => sol.ratioBranchMoments hs κ (t,0)) 0 :=
    (sol.ratioBranchMoments_contDiffAt hs 4 κ).comp
      (f := fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  exact RadialPower.locally_even_sqrt_hasDerivWithinAt hc
    (ht.eventually (sol.ratioBranchMoments_even hs κ))

end RadialShooting

namespace RadialPower

theorem ratioMoments_match_power_family (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ τ : ℝ,
      0 < ρ → ρ ≤ δ → |τ| ≤ δ →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) (s+τ),
      (family s).ratioBranchMoments hs κ (Real.sqrt ρ,τ)=a.momentTuple := by
  obtain ⟨δ,hδ,hmatch⟩ := squaredBranchMoments_match_power_family family hs
  refine ⟨min δ (κ*δ),lt_min hδ (mul_pos hκ hδ),?_⟩
  intro ρ τ hρ hρδ hτ a
  have hqδ : 1/(κ/ρ) ≤ δ := by
    rw [one_div_div]
    exact (div_le_iff₀ hκ).mpr (by simpa only [mul_comm] using hρδ.trans (min_le_right _ _))
  have hh := hmatch (1/ρ) (κ/ρ) (s+τ) (one_div_pos.mpr hρ) (div_pos hκ hρ)
    (by simpa using hρδ.trans (min_le_left _ _)) hqδ
    (by simpa only [add_sub_cancel_left] using hτ.trans (min_le_left _ _)) a
  have hroot : Real.sqrt (1/(κ/ρ))=Real.sqrt ρ/Real.sqrt κ := by
    rw [one_div_div,Real.sqrt_div hρ.le]
  simpa only [one_div_one_div,hroot,add_sub_cancel_left,
    RadialShooting.Solution.ratioBranchMoments,PowerSolution.momentTuple] using hh

end RadialPower

namespace RadialShooting

/-- The zero slice and first reciprocal-parameter jet of the actual
moment branch coincide with the original entire and correction integrals. -/
theorem shiftedRatioMoments_first_jet_matches_family (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ in 𝓝 (0:ℝ),
      (family s).ratioBranchMoments hs κ (0,τ)=(family (s+τ)).entireMomentTuple ∧
      (family s).shiftedRatioMomentCoefficient hs κ τ=correctorMomentFamily family κ (s+τ) := by
  classical
  change FiniteMass (family s) at hs
  obtain ⟨δ,hδ,hmatch⟩ := RadialPower.ratioMoments_match_power_family family hs hκ
  have ht : Tendsto (fun τ : ℝ => s+τ) (𝓝 0) (𝓝 s) := by
    convert! (continuousAt_const.add continuousAt_id :
      ContinuousAt (fun τ : ℝ => s+τ) 0).tendsto using 1
    simp
  have hder := RadialPower.shifted_even_sqrt_hasDerivWithinAt
    ((family s).ratioBranchMoments_contDiffAt hs 4 κ) ((family s).ratioBranchMoments_even hs κ)
  have habs : ∀ᶠ τ : ℝ in 𝓝 0, |τ| ≤ δ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with τ hτ
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hτ
    exact hτ.le
  filter_upwards [hder,habs,ht.eventually ((finite_mass_parameters_isOpen family).mem_nhds hs)]
    with τ hτ hτδ hστ
  obtain ⟨ε,hε,hmatchσ⟩ := RadialPower.ratioMoments_match_power_family family hστ hκ
  have hdb := (family (s+τ)).ratioMoments_hasDerivWithinAt hστ κ
  have he : (fun ρ => (family s).ratioBranchMoments hs κ (Real.sqrt ρ,τ))
      =ᶠ[𝓝[Ioi 0] 0]
      (fun ρ => (family (s+τ)).ratioBranchMoments hστ κ (Real.sqrt ρ,0)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hκ)] with ρ hρ hρδ hρε hρ1 hρκ
    simp only [mem_Ioi,mem_Iio] at hρ hρδ hρε hρ1 hρκ
    have hp : 1 < 1/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρ1)
    have hq : 1 < κ/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρκ)
    let a := RadialPower.globalPowerSolution (1/ρ) (κ/ρ) (s+τ) hp hq
    let a' : RadialPower.PowerSolution (1/ρ) (κ/ρ) (s+τ+0) :=
      { a with initial_u := a.initial_u.trans (by ring) }
    have ha := hmatch ρ τ hρ hρδ.le hτδ a
    have hb := hmatchσ ρ 0 hρ hρε.le (by simpa only [abs_zero] using hε.le) a'
    exact ha.trans hb.symm
  have hz := RadialPower.same_positive_germ_same_value
    hτ.continuousWithinAt hdb.continuousWithinAt he
  have hd := RadialPower.same_positive_germ_same_right_derivative hτ hdb he
  rw [Real.sqrt_zero] at hz
  change (family s).ratioBranchMoments hs κ (0,τ)=
    (family (s+τ)).ratioBranchMoments hστ κ 0 at hz
  rw [(family (s+τ)).ratioBranchMoments_zero hστ κ] at hz
  refine ⟨hz,?_⟩
  change (family s).shiftedRatioMomentCoefficient hs κ τ=
    (family (s+τ)).ratioMomentCoefficient hστ κ at hd
  rw [hd,correctorMomentFamily]
  split_ifs with hh
  · exact (family (s+τ)).ratioMomentCoefficient_eq_firstCorrector_integrals hστ hκ
  · exact (hh hστ).elim

end RadialShooting

#print axioms RadialShooting.Solution.ratioMoments_hasDerivWithinAt
#print axioms RadialPower.ratioMoments_match_power_family
#print axioms RadialShooting.shiftedRatioMoments_first_jet_matches_family
