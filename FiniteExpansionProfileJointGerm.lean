import FiniteExpansionProfileUniformIdentification
import FiniteExpansionMomentUniformIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- One joint ratio/shift germ identifies the literal entire profile and
the true first physical-parameter coefficient, at every nonnegative radius. -/
theorem shiftedRatioBranch_joint_first_jet_matches_family
    (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 0, ∀ r ≥ 0,
      ((family s).realPairEvaluation hs r
          ((family s).ratioSquaredBranch hs (κ₀+p.1) (0,p.2))+
        ((family s).u r,(family s).v r)=((family (s+p.2)).u r,(family (s+p.2)).v r)) ∧
      ((family s).realPairEvaluation hs r
          ((family s).shiftedRatioCoefficient hs (κ₀+p.1) p.2)=
        correctorPairFamily family (κ₀+p.1) (s+p.2) r) := by
  classical
  let γ : ℝ×(ℝ×ℝ) → (ℝ×ℝ)×ℝ := fun z => ((z.1,z.2.1),z.2.2)
  let F : ℝ×(ℝ×ℝ) → ComplexProfilePair :=
    fun z => (family s).centeredRatioBranch hs κ₀ (γ z)
  have hγ : ContDiffAt ℝ 4 γ 0 :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  have hγ0 : γ 0=0 := rfl
  have hc : ContDiffAt ℝ 4 F 0 := by
    have hh := (family s).centeredRatioBranch_contDiffAt hs hκ₀ 4
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have he : (fun z : ℝ×(ℝ×ℝ) => F (-z.1,z.2)) =ᶠ[𝓝 0] F :=
    ((family s).centeredRatioBranch_even hs hκ₀).comp_tendsto hγ.continuousAt.tendsto
  have hder := RadialPower.parameter_even_sqrt_hasDerivWithinAt hc he
  obtain ⟨δ,b,hδ,hb,hbκ,hmatch⟩ := RadialPower.ratioBranch_matches_power_family_uniform family hs hκ₀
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
  change HasDerivWithinAt (fun ρ => (family s).ratioSquaredBranch hs κ (Real.sqrt ρ,p.2))
    ((family s).shiftedRatioCoefficient hs κ p.2) (Ici 0) 0 at hpder
  obtain ⟨ε,hε,hmatchσ⟩ := RadialPower.ratioBranch_matches_power_family family hsp hκ
  intro r hr
  let A := (family s).realPairEvaluation hs r
  let B := (family (s+p.2)).realPairEvaluation hsp r
  let u : ℝ×ℝ := ((family s).u r,(family s).v r)
  let v : ℝ×ℝ := ((family (s+p.2)).u r,(family (s+p.2)).v r)
  have hda := (A.hasFDerivAt.comp_hasDerivWithinAt 0 hpder).add_const u
  have hdb := (B.hasFDerivAt.comp_hasDerivWithinAt 0
    ((family (s+p.2)).ratioBranch_hasDerivWithinAt hsp κ)).add_const v
  have he : (fun ρ => A ((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,p.2))+u)
      =ᶠ[𝓝[Ioi 0] 0] (fun ρ => B ((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt ρ,0))+v) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hκ)] with ρ hρ hρδ hρε hρ1 hρκ
    simp only [mem_Ioi,mem_Iio] at hρ hρδ hρε hρ1 hρκ
    have hp : 1 < 1/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρ1)
    have hq : 1 < κ/ρ := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρκ)
    let a := RadialPower.globalPowerSolution (1/ρ) (κ/ρ) (s+p.2) hp hq
    have ha := hmatch κ hkbound ρ p.2 hρ hρδ.le hpsmall.2 a r hr
    have hb0 : ∀ b : RadialPower.PowerSolution (1/ρ) (κ/ρ) (s+p.2), ∀ R ≥ 0,
        weightedProfileReal ((family (s+p.2)).complexPotentialDataU hsp)
          (((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt ρ,0)).1) R=b.u R-(family (s+p.2)).u R ∧
        weightedProfileReal ((family (s+p.2)).complexPotentialDataV hsp)
          (((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt ρ,0)).2) R=b.v R-(family (s+p.2)).v R := by
      intro b R hR
      let b' : RadialPower.PowerSolution (1/ρ) (κ/ρ) (s+p.2+0) :=
        { b with initial_u := b.initial_u.trans (by ring) }
      exact hmatchσ ρ 0 hρ hρε.le (by simpa only [abs_zero] using hε.le) b' R hR
    have hb :
        weightedProfileReal ((family (s+p.2)).complexPotentialDataU hsp)
          (((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt ρ,0)).1) r=a.u r-(family (s+p.2)).u r ∧
        weightedProfileReal ((family (s+p.2)).complexPotentialDataV hsp)
          (((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt ρ,0)).2) r=a.v r-(family (s+p.2)).v r := by
      exact hb0 a r hr
    apply Prod.ext
    · change weightedProfileReal ((family s).complexPotentialDataU hs)
          (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,p.2)).1) r+(family s).u r=
        weightedProfileReal ((family (s+p.2)).complexPotentialDataU hsp)
          (((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt ρ,0)).1) r+(family (s+p.2)).u r
      rw [ha.1,hb.1]
      ring
    · change weightedProfileReal ((family s).complexPotentialDataV hs)
          (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,p.2)).2) r+(family s).v r=
        weightedProfileReal ((family (s+p.2)).complexPotentialDataV hsp)
          (((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt ρ,0)).2) r+(family (s+p.2)).v r
      rw [ha.2,hb.2]
      ring
  have hd := RadialPower.same_positive_germ_same_right_derivative hda hdb he
  have hz := RadialPower.same_positive_germ_same_value hda.continuousWithinAt hdb.continuousWithinAt he
  change A ((family s).ratioSquaredBranch hs κ (Real.sqrt 0,p.2))+u=
    B ((family (s+p.2)).ratioSquaredBranch hsp κ (Real.sqrt 0,0))+v at hz
  rw [Real.sqrt_zero] at hz
  have hzero : (family (s+p.2)).ratioSquaredBranch hsp κ ((0:ℝ),(0:ℝ))=0 :=
    (family (s+p.2)).ratioSquaredBranch_zero hsp κ
  rw [hzero,map_zero,zero_add] at hz
  have hid := (family (s+p.2)).ratioBranchCoefficient_eq_firstCorrector hsp hκ r hr
  change A ((family s).shiftedRatioCoefficient hs κ p.2)=B ((family (s+p.2)).ratioBranchCoefficient hsp κ) at hd
  refine ⟨hz,?_⟩
  rw [hd,correctorPairFamily]
  split_ifs with hh
  · exact Prod.ext hid.1 hid.2
  · exact (hh hsp).elim

end RadialShooting

#print axioms RadialShooting.shiftedRatioBranch_joint_first_jet_matches_family
