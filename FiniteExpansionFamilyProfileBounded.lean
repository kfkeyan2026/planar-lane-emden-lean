import FiniteExpansionJointCentralBounded
import FiniteExpansionJointValueBounded
import FiniteExpansionFamilyProfileLocalC1
import FiniteExpansionJointValueNorm
import FiniteExpansionProfileJointFiniteIdentification
import FiniteExpansionCentralFiniteNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff

noncomputable section

namespace RadialPower

def pairRadialLogBounded (f : ℝ → ℝ×ℝ) : Prop :=
  RadialLogBounded (fun r => (f r).1) ∧ RadialLogBounded (fun r => (f r).2)

def finiteFamilyProfileC1GaugesBounded
    (family : ∀ s, RadialShooting.Solution s)
    (κ σ ρ : ℝ)
    (powerFamily : ∀ s, PowerSolution (1 / ρ) (κ / ρ) s) : Prop :=
  pairRadialLogBounded (fun r =>
    ((powerFamily σ).u r, (powerFamily σ).v r) -
      ((family σ).u r, (family σ).v r) -
      ρ • correctorPairFamily family κ σ r) ∧
  pairRadialLogBounded (fun r =>
    deriv (fun s => ((powerFamily s).u r, (powerFamily s).v r)) σ -
      deriv (fun s => ((family s).u r, (family s).v r)) σ -
      ρ • deriv (fun s => correctorPairFamily family κ s r) σ)

private theorem pairRadialLogBounded_realPairEvaluation
    {s : ℝ} (sol : RadialShooting.Solution s) (hs : FiniteMass sol)
    (f : ℝ → ℝ×ℝ) (y : ComplexProfilePair)
    (h : ∀ r ≥ 0, f r=sol.realPairEvaluation hs r y)
    (hu : RadialLogBounded (weightedProfileReal (sol.complexPotentialDataU hs) y.1))
    (hv : RadialLogBounded (weightedProfileReal (sol.complexPotentialDataV hs) y.2)) :
    pairRadialLogBounded f := by
  constructor
  · apply hu.congr_on_nonnegative
    intro r hr
    exact congrArg Prod.fst ((h r hr).trans (sol.realPairEvaluation_apply hs r y)).symm
  · apply hv.congr_on_nonnegative
    intro r hr
    exact congrArg Prod.snd ((h r hr).trans (sol.realPairEvaluation_apply hs r y)).symm

private theorem pairRadialLogNorm_realPairEvaluation
    {s : ℝ} (sol : RadialShooting.Solution s) (hs : FiniteMass sol)
    (f : ℝ → ℝ × ℝ) (y : ComplexProfilePair)
    (h : ∀ r ≥ 0, f r = sol.realPairEvaluation hs r y) :
    pairRadialLogNorm f =
      radialLogNorm (weightedProfileReal (sol.complexPotentialDataU hs) y.1) +
      radialLogNorm (weightedProfileReal (sol.complexPotentialDataV hs) y.2) := by
  unfold pairRadialLogNorm
  congr 1
  · apply radialLogNorm_congr_on_nonnegative
    intro r hr
    exact congrArg Prod.fst
      ((h r hr).trans (sol.realPairEvaluation_apply hs r y))
  · apply radialLogNorm_congr_on_nonnegative
    intro r hr
    exact congrArg Prod.snd
      ((h r hr).trans (sol.realPairEvaluation_apply hs r y))

theorem finite_family_profile_C1_bounded_uniform_local
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ b C : ℝ, 0 < δ ∧ 0 < b ∧ 0 < C ∧ b < κ₀ ∧
      ∀ p : ℝ × ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Ioc 0 δ,
      ∀ powerFamily : ∀ σ, PowerSolution (1 / ρ) ((κ₀ + p.1) / ρ) σ,
      (∀ r ≥ 0, DifferentiableAt ℝ
        (fun σ => ((powerFamily σ).u r, (powerFamily σ).v r)) (s + p.2)) ∧
      finiteFamilyProfileC1GaugesBounded family (κ₀ + p.1) (s + p.2) ρ powerFamily ∧
      finiteFamilyProfileC1Remainder family (κ₀ + p.1) (s + p.2) ρ
        powerFamily ≤ C * ρ ^ 2 := by
  change FiniteMass (family s) at hs
  obtain ⟨bV, CV, hbV, hCV, hV⟩ :=
    (family s).centeredRatioValue_full_log_bounded_uniform_remainder hs hκ₀
  obtain ⟨bD, CD, hbD, hCD, hD⟩ :=
    (family s).centeredRatioCentral_full_log_bounded_uniform_remainder hs hκ₀
  obtain ⟨δF, bF, hδF, hbF, hbFκ, hF⟩ :=
    finitePairFamily_joint_hasDerivAt_from_ratioBranch family hs hκ₀
  obtain ⟨δI, bI, hδI, hbI, hbIκ, hI⟩ :=
    ratioBranch_matches_power_family_uniform family hs hκ₀
  obtain ⟨bJ, hbJ, hJ⟩ :=
    positive_closed_ball_of_eventually_zero
      (shiftedRatioBranch_joint_first_jet_matches_family family hs hκ₀)
  obtain ⟨bK, hbK, hK⟩ :=
    positive_closed_ball_of_eventually_zero
      (shiftedRatioBranch_joint_central_jet_matches_family family hs hκ₀)

  let b := min bV (min bD (min bF (min bI (min δI (min bJ bK)))))
  let δ := min δF (min δI (min (bV ^ 2) (bD ^ 2)))
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hbs :
      b ≤ bV ∧ b ≤ bD ∧ b ≤ bF ∧ b ≤ bI ∧
      b ≤ δI ∧ b ≤ bJ ∧ b ≤ bK := by
    dsimp [b]
    grind [min_le_left, min_le_right]
  have hδs : δ ≤ δF ∧ δ ≤ δI ∧ δ ≤ bV ^ 2 ∧ δ ≤ bD ^ 2 := by
    dsimp [δ]
    grind [min_le_left, min_le_right]

  refine ⟨δ, b, CV + CD, hδ, hb, add_pos hCV hCD,
    lt_of_le_of_lt hbs.2.2.1 hbFκ, ?_⟩
  intro p hp ρ hρ powerFamily
  have hpV : ‖p‖ ≤ bV := hp.trans hbs.1
  have hpD : ‖p‖ ≤ bD := hp.trans hbs.2.1
  have hpF : ‖p‖ ≤ bF := hp.trans hbs.2.2.1
  have hpI : ‖p‖ ≤ bI := hp.trans hbs.2.2.2.1
  have hpτ : |p.2| ≤ δI := by
    have h : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    simpa only [Real.norm_eq_abs] using
      h.trans (hp.trans hbs.2.2.2.2.1)
  have hpκ : |(κ₀ + p.1) - κ₀| ≤ bI := by
    have h : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    simpa only [add_sub_cancel_left, Real.norm_eq_abs] using h.trans hpI
  have hρF : ρ ∈ Ioc 0 δF :=
    ⟨hρ.1, hρ.2.trans hδs.1⟩
  have hρV : ρ ∈ Icc 0 (bV ^ 2) :=
    ⟨le_of_lt hρ.1, hρ.2.trans hδs.2.2.1⟩
  have hρD : ρ ∈ Icc 0 (bD ^ 2) :=
    ⟨le_of_lt hρ.1, hρ.2.trans hδs.2.2.2⟩
  have hj := hJ p (hp.trans hbs.2.2.2.2.2.1)
  have hk := hK p (hp.trans hbs.2.2.2.2.2.2)
  have hf := hF p hpF ρ hρF powerFamily
  refine ⟨fun r hr => (hf r hr).differentiableAt, ?_⟩

  let B := (family s).centeredRatioBranch hs κ₀
  let yV : ComplexProfilePair :=
    B ((Real.sqrt ρ, p.1), p.2) -
      B ((0, p.1), p.2) -
      ρ • ((1 / 2 : ℝ) • iteratedDeriv 2
        (fun t => B ((t, p.1), p.2)) 0)
  let yD : ComplexProfilePair :=
    lastParameterPartial B ((Real.sqrt ρ, p.1), p.2) -
      lastParameterPartial B ((0, p.1), p.2) -
      ρ • ((1 / 2 : ℝ) • iteratedDeriv 2
        (fun t => lastParameterPartial B ((t, p.1), p.2)) 0)

  have heV : ∀ r ≥ 0,
      ((powerFamily (s + p.2)).u r, (powerFamily (s + p.2)).v r) -
        ((family (s + p.2)).u r, (family (s + p.2)).v r) -
        ρ • correctorPairFamily family (κ₀ + p.1) (s + p.2) r =
      (family s).realPairEvaluation hs r yV := by
    intro r hr
    obtain ⟨hiU, hiV⟩ :=
      hI (κ₀ + p.1) hpκ ρ p.2 hρ.1
        (hρ.2.trans hδs.2.1) hpτ (powerFamily (s + p.2)) r hr
    obtain ⟨hj0, hj2⟩ := hj r hr
    have hi :
        (family s).realPairEvaluation hs r
            (B ((Real.sqrt ρ, p.1), p.2)) +
          ((family s).u r, (family s).v r) =
        ((powerFamily (s + p.2)).u r, (powerFamily (s + p.2)).v r) := by
      apply Prod.ext
      · simpa [B, Solution.centeredRatioBranch,
          Solution.realPairEvaluation_apply] using
          (sub_add_cancel ((powerFamily (s + p.2)).u r)
            ((family s).u r) ▸ congrArg
              (fun x : ℝ => x + (family s).u r) hiU)
      · simpa [B, Solution.centeredRatioBranch,
          Solution.realPairEvaluation_apply] using
          (sub_add_cancel ((powerFamily (s + p.2)).v r)
            ((family s).v r) ▸ congrArg
              (fun x : ℝ => x + (family s).v r) hiV)
    change (family s).realPairEvaluation hs r (B ((0, p.1), p.2)) +
      ((family s).u r, (family s).v r) =
      ((family (s + p.2)).u r, (family (s + p.2)).v r) at hj0
    change (family s).realPairEvaluation hs r
      ((1 / 2 : ℝ) • iteratedDeriv 2
        (fun t => B ((t, p.1), p.2)) 0) =
      correctorPairFamily family (κ₀ + p.1) (s + p.2) r at hj2
    have hpair :
        ((powerFamily (s + p.2)).u r, (powerFamily (s + p.2)).v r) -
          ((family (s + p.2)).u r, (family (s + p.2)).v r) =
        (family s).realPairEvaluation hs r (B ((Real.sqrt ρ, p.1), p.2)) -
          (family s).realPairEvaluation hs r (B ((0, p.1), p.2)) := by
      apply Prod.ext
      · have hi1 := congrArg Prod.fst hi
        have hj1 := congrArg Prod.fst hj0
        change
          ((family s).realPairEvaluation hs r
            (B ((Real.sqrt ρ, p.1), p.2))).1 + (family s).u r =
          (powerFamily (s + p.2)).u r at hi1
        change
          ((family s).realPairEvaluation hs r
            (B ((0, p.1), p.2))).1 + (family s).u r =
          (family (s + p.2)).u r at hj1
        change
          (powerFamily (s + p.2)).u r - (family (s + p.2)).u r =
          ((family s).realPairEvaluation hs r
            (B ((Real.sqrt ρ, p.1), p.2))).1 -
          ((family s).realPairEvaluation hs r
            (B ((0, p.1), p.2))).1
        linarith
      · have hi2 := congrArg Prod.snd hi
        have hj2' := congrArg Prod.snd hj0
        change
          ((family s).realPairEvaluation hs r
            (B ((Real.sqrt ρ, p.1), p.2))).2 + (family s).v r =
          (powerFamily (s + p.2)).v r at hi2
        change
          ((family s).realPairEvaluation hs r
            (B ((0, p.1), p.2))).2 + (family s).v r =
          (family (s + p.2)).v r at hj2'
        change
          (powerFamily (s + p.2)).v r - (family (s + p.2)).v r =
          ((family s).realPairEvaluation hs r
            (B ((Real.sqrt ρ, p.1), p.2))).2 -
          ((family s).realPairEvaluation hs r
            (B ((0, p.1), p.2))).2
        linarith
    dsimp [yV]
    rw [map_sub, map_sub, map_smul, hj2]
    exact congrArg
      (fun z : ℝ × ℝ =>
        z - ρ • correctorPairFamily family (κ₀ + p.1) (s + p.2) r)
      hpair

  have heD : ∀ r ≥ 0,
      deriv (fun σ => ((powerFamily σ).u r, (powerFamily σ).v r)) (s + p.2) -
        deriv (fun σ => ((family σ).u r, (family σ).v r)) (s + p.2) -
        ρ • deriv (fun σ => correctorPairFamily family (κ₀ + p.1) σ r)
          (s + p.2) =
      (family s).realPairEvaluation hs r yD := by
    intro r hr
    obtain ⟨hk0, hk2⟩ := hk r hr
    rw [(hf r hr).deriv, hk0, hk2]
    simp only [yD, B, map_sub, map_smul]

  have hbValue := hV p hpV ρ hρV
  have hbDeriv := hD p hpD ρ hρD
  refine ⟨?_,?_⟩
  · exact ⟨pairRadialLogBounded_realPairEvaluation (family s) hs _ yV heV
      hbValue.1 hbValue.2.1,
      pairRadialLogBounded_realPairEvaluation (family s) hs _ yD heD
      hbDeriv.1 hbDeriv.2.1⟩
  · unfold finiteFamilyProfileC1Remainder
    rw [pairRadialLogNorm_realPairEvaluation (family s) hs _ yV heV,
      pairRadialLogNorm_realPairEvaluation (family s) hs _ yD heD]
    have hv := hbValue.2.2
    have hd := hbDeriv.2.2
    change
      radialLogNorm (weightedProfileReal ((family s).complexPotentialDataU hs) yV.1) +
        radialLogNorm (weightedProfileReal ((family s).complexPotentialDataV hs) yV.2)
          ≤ CV * ρ ^ 2 at hv
    change
      radialLogNorm (weightedProfileReal ((family s).complexPotentialDataU hs) yD.1) +
        radialLogNorm (weightedProfileReal ((family s).complexPotentialDataV hs) yD.2)
          ≤ CD * ρ ^ 2 at hd
    calc
      _ ≤ CV * ρ ^ 2 + CD * ρ ^ 2 := add_le_add hv hd
      _ = (CV + CD) * ρ ^ 2 := (add_mul CV CD (ρ ^ 2)).symm

end RadialPower

#print axioms RadialPower.finite_family_profile_C1_bounded_uniform_local
