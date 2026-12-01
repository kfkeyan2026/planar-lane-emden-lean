import FiniteExpansionMomentUniformIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- The zero slice and first physical-rho jet agree with the literal
entire and corrector moment families on one joint ratio/initial-value germ. -/
theorem shiftedRatioMoments_joint_first_jet_matches_family
    (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 0,
      (family s).ratioBranchMoments hs (κ₀+p.1) (0,p.2)=
        (family (s+p.2)).entireMomentTuple ∧
      (family s).shiftedRatioMomentCoefficient hs (κ₀+p.1) p.2=
        correctorMomentFamily family (κ₀+p.1) (s+p.2) := by
  classical
  let γ : ℝ×(ℝ×ℝ) → (ℝ×ℝ)×ℝ := fun z => ((z.1,z.2.1),z.2.2)
  let F : ℝ×(ℝ×ℝ) → (ℝ×ℝ)×(ℝ×ℝ) :=
    fun z => (family s).centeredRatioMoments hs κ₀ (γ z)
  have hγ : ContDiffAt ℝ 4 γ 0 :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  have hγ0 : γ 0=0 := rfl
  have hc : ContDiffAt ℝ 4 F 0 := by
    have hh := (family s).centeredRatioMoments_contDiffAt hs hκ₀ 4
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have he : (fun z : ℝ×(ℝ×ℝ) => F (-z.1,z.2)) =ᶠ[𝓝 0] F :=
    ((family s).centeredRatioMoments_even hs hκ₀).comp_tendsto hγ.continuousAt.tendsto
  have hder := RadialPower.parameter_even_sqrt_hasDerivWithinAt hc he
  obtain ⟨δ,b,hδ,hb,hbκ,hmatch⟩ := RadialPower.ratioMoments_match_power_family_uniform family hs hκ₀
  have hsmall : ∀ᶠ p : ℝ×ℝ in 𝓝 0, |p.1| ≤ b ∧ |p.2| ≤ δ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ×ℝ) (lt_min hb hδ)] with p hp
    rw [Metric.mem_ball,dist_zero_right] at hp
    exact ⟨by simpa only [Real.norm_eq_abs] using
      ((norm_fst_le p).trans hp.le).trans (min_le_left _ _),
      by simpa only [Real.norm_eq_abs] using
        ((norm_snd_le p).trans hp.le).trans (min_le_right _ _)⟩
  have ht : Tendsto (fun p : ℝ×ℝ => s+p.2) (𝓝 0) (𝓝 s) := by
    convert! (continuousAt_const.add continuousAt_snd :
      ContinuousAt (fun p : ℝ×ℝ => s+p.2) 0).tendsto using 1
    simp
  filter_upwards [hder,hsmall,ht.eventually ((finite_mass_parameters_isOpen family).mem_nhds hs)]
    with p hpder hpsmall hsp
  let κ := κ₀+p.1
  have hκ : 0 < κ := by
    have hh := (abs_le.mp hpsmall.1).1
    dsimp [κ]
    linarith
  have hkbound : |κ-κ₀| ≤ b := by simpa [κ] using hpsmall.1
  change HasDerivWithinAt (fun ρ => (family s).ratioBranchMoments hs κ (Real.sqrt ρ,p.2))
    ((family s).shiftedRatioMomentCoefficient hs κ p.2) (Ici 0) 0 at hpder
  obtain ⟨ε,hε,hmatchσ⟩ := RadialPower.ratioMoments_match_power_family family hsp hκ
  have hdb := (family (s+p.2)).ratioMoments_hasDerivWithinAt hsp κ
  have hsame : (fun ρ => (family s).ratioBranchMoments hs κ (Real.sqrt ρ,p.2))
      =ᶠ[𝓝[Ioi 0] 0]
      (fun ρ => (family (s+p.2)).ratioBranchMoments hsp κ (Real.sqrt ρ,0)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hκ)] with ρ hρ hρδ hρε hρ1 hρκ
    simp only [mem_Ioi,mem_Iio] at hρ hρδ hρε hρ1 hρκ
    have hp : 1 < 1/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρ1)
    have hq : 1 < κ/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρκ)
    let a := RadialPower.globalPowerSolution (1/ρ) (κ/ρ) (s+p.2) hp hq
    let a' : RadialPower.PowerSolution (1/ρ) (κ/ρ) (s+p.2+0) :=
      { a with initial_u := a.initial_u.trans (by ring) }
    have ha := hmatch κ hkbound ρ p.2 hρ hρδ.le hpsmall.2 a
    have ha' := hmatchσ ρ 0 hρ hρε.le (by simpa only [abs_zero] using hε.le) a'
    exact ha.trans ha'.symm
  have hz := RadialPower.same_positive_germ_same_value
    hpder.continuousWithinAt hdb.continuousWithinAt hsame
  have hd := RadialPower.same_positive_germ_same_right_derivative hpder hdb hsame
  rw [Real.sqrt_zero] at hz
  change (family s).ratioBranchMoments hs κ (0,p.2)=
    (family (s+p.2)).ratioBranchMoments hsp κ 0 at hz
  rw [(family (s+p.2)).ratioBranchMoments_zero hsp κ] at hz
  refine ⟨hz,?_⟩
  change (family s).shiftedRatioMomentCoefficient hs κ p.2=
    (family (s+p.2)).ratioMomentCoefficient hsp κ at hd
  rw [hd,correctorMomentFamily]
  split_ifs with hh
  · exact (family (s+p.2)).ratioMomentCoefficient_eq_firstCorrector_integrals hsp hκ
  · exact (hh hsp).elim

end RadialShooting

#print axioms RadialShooting.shiftedRatioMoments_joint_first_jet_matches_family
