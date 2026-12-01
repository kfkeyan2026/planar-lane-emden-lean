import FiniteExpansionShiftedCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.realPairEvaluation {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (r : ℝ) : ComplexProfilePair →L[ℝ] ℝ×ℝ :=
  (((sol.complexPotentialDataU hs).weightedRealEvaluation r).comp
    (ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace)).prod
  (((sol.complexPotentialDataV hs).weightedRealEvaluation r).comp
    (ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace))

theorem Solution.realPairEvaluation_apply {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (r : ℝ) (y : ComplexProfilePair) :
    sol.realPairEvaluation hs r y=
      (weightedProfileReal (sol.complexPotentialDataU hs) y.1 r,
       weightedProfileReal (sol.complexPotentialDataV hs) y.2 r) := rfl

/-- A total notation for the existing corrector on its open finite-mass
parameter set; values outside that set have no role in local derivatives. -/
def correctorPairFamily (family : ∀ s, Solution s) (κ σ r : ℝ) : ℝ×ℝ := by
  classical
  exact if hσ : σ ∈ finiteMassParameters family then
    ((firstCorrector (family σ) hσ κ).X r,(firstCorrector (family σ) hσ κ).Y r)
  else 0

theorem shiftedRatioBranch_first_jet_matches_family (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ r ≥ 0,
      ((family s).realPairEvaluation hs r ((family s).ratioSquaredBranch hs κ (0,τ))+
        ((family s).u r,(family s).v r)=((family (s+τ)).u r,(family (s+τ)).v r)) ∧
      ((family s).realPairEvaluation hs r ((family s).shiftedRatioCoefficient hs κ τ)=
        correctorPairFamily family κ (s+τ) r) := by
  classical
  change FiniteMass (family s) at hs
  obtain ⟨δ,hδ,hmatch⟩ := RadialPower.ratioBranch_matches_power_family family hs hκ
  have ht : Tendsto (fun τ : ℝ => s+τ) (𝓝 0) (𝓝 s) := by
    convert! (continuousAt_const.add continuousAt_id :
      ContinuousAt (fun τ : ℝ => s+τ) 0).tendsto using 1
    simp
  have hder := RadialPower.shifted_even_sqrt_hasDerivWithinAt
    ((family s).ratioSquaredBranch_contDiffAt hs 4 κ) ((family s).ratioSquaredBranch_even hs κ)
  have habs : ∀ᶠ τ : ℝ in 𝓝 0, |τ| ≤ δ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with τ hτ
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hτ
    exact hτ.le
  filter_upwards [hder,habs,ht.eventually ((finite_mass_parameters_isOpen family).mem_nhds hs)]
    with τ hτ hτδ hστ
  obtain ⟨ε,hε,hmatchσ⟩ := RadialPower.ratioBranch_matches_power_family family hστ hκ
  intro r hr
  let A := (family s).realPairEvaluation hs r
  let B := (family (s+τ)).realPairEvaluation hστ r
  let u : ℝ×ℝ := ((family s).u r,(family s).v r)
  let v : ℝ×ℝ := ((family (s+τ)).u r,(family (s+τ)).v r)
  have hda := (A.hasFDerivAt.comp_hasDerivWithinAt 0 hτ).add_const u
  have hdb := (B.hasFDerivAt.comp_hasDerivWithinAt 0
    ((family (s+τ)).ratioBranch_hasDerivWithinAt hστ κ)).add_const v
  have he : (fun ρ => A ((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ))+u)
      =ᶠ[𝓝[Ioi 0] 0] (fun ρ => B ((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt ρ,0))+v) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hκ)] with ρ hρ hρδ hρε hρ1 hρκ
    simp only [mem_Ioi,mem_Iio] at hρ hρδ hρε hρ1 hρκ
    have hp : 1 < 1/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρ1)
    have hq : 1 < κ/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρκ)
    let a := RadialPower.globalPowerSolution (1/ρ) (κ/ρ) (s+τ) hp hq
    have ha := hmatch ρ τ hρ hρδ.le hτδ a r hr
    have hb0 : ∀ b : RadialPower.PowerSolution (1/ρ) (κ/ρ) (s+τ), ∀ R ≥ 0,
        weightedProfileReal ((family (s+τ)).complexPotentialDataU hστ)
          (((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt ρ,0)).1) R=b.u R-(family (s+τ)).u R ∧
        weightedProfileReal ((family (s+τ)).complexPotentialDataV hστ)
          (((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt ρ,0)).2) R=b.v R-(family (s+τ)).v R := by
      intro b R hR
      let b' : RadialPower.PowerSolution (1/ρ) (κ/ρ) (s+τ+0) :=
        { b with initial_u := b.initial_u.trans (by ring) }
      exact hmatchσ ρ 0 hρ hρε.le (by simpa only [abs_zero] using hε.le) b' R hR
    have hb :
        weightedProfileReal ((family (s+τ)).complexPotentialDataU hστ)
          (((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt ρ,0)).1) r=a.u r-(family (s+τ)).u r ∧
        weightedProfileReal ((family (s+τ)).complexPotentialDataV hστ)
          (((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt ρ,0)).2) r=a.v r-(family (s+τ)).v r := by
      exact hb0 a r hr
    apply Prod.ext
    · change weightedProfileReal ((family s).complexPotentialDataU hs)
          (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).1) r+(family s).u r=
        weightedProfileReal ((family (s+τ)).complexPotentialDataU hστ)
          (((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt ρ,0)).1) r+(family (s+τ)).u r
      rw [ha.1,hb.1]
      ring
    · change weightedProfileReal ((family s).complexPotentialDataV hs)
          (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).2) r+(family s).v r=
        weightedProfileReal ((family (s+τ)).complexPotentialDataV hστ)
          (((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt ρ,0)).2) r+(family (s+τ)).v r
      rw [ha.2,hb.2]
      ring
  have hd := RadialPower.same_positive_germ_same_right_derivative hda hdb he
  have hz := RadialPower.same_positive_germ_same_value hda.continuousWithinAt hdb.continuousWithinAt he
  change A ((family s).ratioSquaredBranch hs κ (Real.sqrt 0,τ))+u=
    B ((family (s+τ)).ratioSquaredBranch hστ κ (Real.sqrt 0,0))+v at hz
  rw [Real.sqrt_zero] at hz
  have hzero : (family (s+τ)).ratioSquaredBranch hστ κ ((0:ℝ),(0:ℝ))=0 :=
    (family (s+τ)).ratioSquaredBranch_zero hστ κ
  rw [hzero,map_zero,zero_add] at hz
  have hid := (family (s+τ)).ratioBranchCoefficient_eq_firstCorrector hστ hκ r hr
  change A ((family s).shiftedRatioCoefficient hs κ τ)=B ((family (s+τ)).ratioBranchCoefficient hστ κ) at hd
  refine ⟨hz,?_⟩
  rw [hd,correctorPairFamily]
  split_ifs with hh
  · exact Prod.ext hid.1 hid.2
  · exact (hh hστ).elim

theorem shiftedRatioCoefficient_matches_corrector_family (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ r ≥ 0,
      (family s).realPairEvaluation hs r ((family s).shiftedRatioCoefficient hs κ τ)=
        correctorPairFamily family κ (s+τ) r := by
  filter_upwards [shiftedRatioBranch_first_jet_matches_family family hs hκ] with τ hτ
  exact fun r hr => (hτ r hr).2

theorem shiftedRatioBranch_zero_matches_entire_family (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ r ≥ 0,
      (family s).realPairEvaluation hs r ((family s).ratioSquaredBranch hs κ (0,τ))+
        ((family s).u r,(family s).v r)=((family (s+τ)).u r,(family (s+τ)).v r) := by
  filter_upwards [shiftedRatioBranch_first_jet_matches_family family hs hκ] with τ hτ
  exact fun r hr => (hτ r hr).1

end RadialShooting

#print axioms RadialShooting.shiftedRatioCoefficient_matches_corrector_family
