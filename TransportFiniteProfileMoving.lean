import TransportMovingEvaluation
import LinearFiniteProfileContinuity
import FiniteExpansionProfileJointFiniteIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
noncomputable section
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
namespace RadialPower

theorem realPairEvaluation_joint_continuous
    {s : ℝ} (a : RadialShooting.Solution s) (ha : FiniteMass a) :
    Continuous (fun z : ComplexProfilePair × ℝ =>
      a.realPairEvaluation ha (max z.2 0) z.1) := by
  have one (d : ComplexPotentialData) : Continuous
      (fun z : LogProfileSpace × ℝ => weightedProfileReal d z.1 (max z.2 0)) := by
    have hr : Continuous (fun z : LogProfileSpace × ℝ => max z.2 0) :=
      continuous_snd.max continuous_const
    have hW := (globalLogWeight_continuousOn d.B_continuous).comp hr.continuousOn
      (show MapsTo (fun z : LogProfileSpace × ℝ => max z.2 0) univ (Ici 0) from
        fun z _ => show 0 ≤ max z.2 0 from le_max_right _ _)
    have he := Complex.continuous_re.comp
      (ProjectedLinear.profileExtend_joint_continuous.comp (continuous_fst.prodMk hr))
    exact continuousOn_univ.mp (hW.mul he.continuousOn)
  exact ((one (a.complexPotentialDataU ha)).comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk
    ((one (a.complexPotentialDataV ha)).comp
      (continuous_fst.snd.prodMk continuous_snd))

/-- Both the initial parameter and the physical radius move.  The same
actual finite-power family occurs throughout; its parameter derivative is
obtained from the constructed Banach branch, not assumed for this curve. -/
theorem finitePairFamily_moving_parameter_radius
    (family : ∀ s, RadialShooting.Solution s) {s κ₀ : ℝ}
    (hs : s ∈ finiteMassParameters family) (hκ₀ : 0 < κ₀) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ b < κ₀ ∧
    ∀ p : ℝ × ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Ioc 0 δ,
    ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) ((κ₀+p.1)/ρ) σ,
    ∀ σ r : ℝ → ℝ, ∀ σ' r' : ℝ,
      σ 0 = s+p.2 → HasDerivAt σ σ' 0 → HasDerivAt r r' 0 →
      (∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ r t) →
      HasDerivAt (fun t => ((powerFamily (σ t)).u (r t), (powerFamily (σ t)).v (r t)))
        (r' • (deriv (powerFamily (σ 0)).u (r 0), deriv (powerFamily (σ 0)).v (r 0)) +
          σ' • deriv (fun τ => ((powerFamily τ).u (r 0), (powerFamily τ).v (r 0))) (σ 0)) 0 := by
  obtain ⟨D,B,hD,hB,hBκ,hmatch⟩ := ratioBranch_matches_power_family_uniform family hs hκ₀
  obtain ⟨δF,bF,hδF,hbF,hbFκ,hF⟩ :=
    finitePairFamily_joint_hasDerivAt_from_ratioBranch family hs hκ₀
  let γ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z => ((Real.sqrt z.1,z.2.1),z.2.2)
  have hγ : ContinuousAt γ 0 :=
    ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd.fst).prodMk continuousAt_snd.snd
  have hγ0 : γ 0=0 := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := by simpa only [hγ0] using hγ.tendsto
  have hreg := ht.eventually
    (((family s).centeredRatioBranch_contDiffAt hs hκ₀ 1).eventually (by simp))
  obtain ⟨ε,hε,hεreg⟩ := Metric.mem_nhds_iff.mp hreg
  let b := min bF (min (B/2) (min (D/2) (ε/2)))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbF' : b ≤ bF := min_le_left _ _
  have hbB : b ≤ B/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbD : b ≤ D/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hbε : b ≤ ε/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min δF (min D (ε/2)),b,by positivity,hb,hbF'.trans_lt hbFκ,?_⟩
  intro p hp ρ hρ powerFamily σ r σ' r' hσ0 hσ hr hrpos
  have hp1 : |p.1| ≤ b := by simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans hp
  have hp2 : |p.2| ≤ b := by simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans hp
  have hρD : ρ ≤ D := hρ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρε : ρ ≤ ε/2 := hρ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκB : |(κ₀+p.1)-κ₀| ≤ B := by
    simpa only [add_sub_cancel_left] using hp1.trans (hbB.trans (by linarith))
  have hpD : |p.2| < D := (hp2.trans hbD).trans_lt (by linarith)
  have hpoint : (ρ,p) ∈ Metric.ball (0:ℝ×(ℝ×ℝ)) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨by simpa only [Real.norm_eq_abs,abs_of_pos hρ.1] using
      hρε.trans_lt (by linarith), (hp.trans hbε).trans_lt (by linarith)⟩
  have hbranch : ContDiffAt ℝ 1 ((family s).centeredRatioBranch hs κ₀)
      ((Real.sqrt ρ,p.1),p.2) := hεreg hpoint
  let Bσ := fun τ => (family s).centeredRatioBranch hs κ₀ ((Real.sqrt ρ,p.1),τ)
  let dB := lastParameterPartial ((family s).centeredRatioBranch hs κ₀)
    ((Real.sqrt ρ,p.1),p.2)
  have hdB : HasDerivAt Bσ dB p.2 :=
    ((hbranch.comp (f := fun τ : ℝ => ((Real.sqrt ρ,p.1),τ)) p.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)).hasDerivAt
  have harg : σ 0-s=p.2 := by rw [hσ0]; ring
  have hcurve : HasDerivAt (fun t => Bσ (σ t-s)-Bσ p.2) (σ' • dB) 0 := by
    exact (hdB.scomp_of_eq 0 (hσ.sub_const s) harg.symm).sub_const (Bσ p.2)
  let A := fun t => (family s).realPairEvaluation hs (max (r t) 0)
  have hfixed : HasDerivAt (fun t => A t (Bσ (σ 0-s)-Bσ p.2)) 0 0 := by
    simpa only [harg,sub_self,map_zero] using hasDerivAt_const (0:ℝ) (0:ℝ×ℝ)
  have hpair : ContinuousAt (fun z : ComplexProfilePair × ℝ => (z.1,r z.2))
      (σ' • dB,0) := continuousAt_fst.prodMk
        (ContinuousAt.comp (f := fun z : ComplexProfilePair × ℝ => z.2)
          (x := (σ' • dB,0)) hr.continuousAt continuousAt_snd)
  have heval : ContinuousAt (fun z : ComplexProfilePair × ℝ => A z.2 z.1) (σ' • dB,0) :=
    ContinuousAt.comp (f := fun z : ComplexProfilePair × ℝ => (z.1,r z.2))
      (x := (σ' • dB,0))
      (realPairEvaluation_joint_continuous (family s) hs).continuousAt hpair
  have hevalder := Matching.moving_linear_evaluation_hasDerivAt A hcurve hfixed heval
  have hr0 : 0 ≤ r 0 := hrpos.self_of_nhds
  have hbase : HasDerivAt (fun t =>
      ((powerFamily (σ 0)).u (r t), (powerFamily (σ 0)).v (r t)))
      (r' • (deriv (powerFamily (σ 0)).u (r 0), deriv (powerFamily (σ 0)).v (r 0))) 0 := by
    have hu := ((powerFamily (σ 0)).equation_u.derivative (r 0) hr0).comp 0 hr
    have hv := ((powerFamily (σ 0)).equation_v.derivative (r 0) hr0).comp 0 hr
    simpa only [(powerFamily (σ 0)).equation_u.slope_eq_deriv hr0,
      (powerFamily (σ 0)).equation_v.slope_eq_deriv hr0,Prod.smul_mk,smul_eq_mul,mul_comm,
      Function.comp_def]
      using hu.prodMk hv
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), |σ t-s| < D :=
    (hσ.continuousAt.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (by simpa only [Pi.sub_apply,harg] using hpD))
  have hre (τ R : ℝ) (hτ : |τ-s| ≤ D) (hR : 0 ≤ R) :
      (family s).realPairEvaluation hs R (Bσ (τ-s)) + ((family s).u R,(family s).v R) =
        ((powerFamily τ).u R,(powerFamily τ).v R) := by
    have hid : s+(τ-s)=τ := by ring
    have hh := hmatch (κ₀+p.1) hκB ρ (τ-s) hρ.1 hρD hτ
      (powerFamily (s+(τ-s))) R hR
    rw [hid] at hh
    apply Prod.ext
    · change weightedProfileReal _ _ R + _ = _
      exact (eq_sub_iff_add_eq.mp hh.1)
    · change weightedProfileReal _ _ R + _ = _
      exact (eq_sub_iff_add_eq.mp hh.2)
  have heq : (fun t => ((powerFamily (σ 0)).u (r t),(powerFamily (σ 0)).v (r t)) +
      A t (Bσ (σ t-s)-Bσ p.2)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => ((powerFamily (σ t)).u (r t),(powerFamily (σ t)).v (r t))) := by
    filter_upwards [hrpos,hnear] with t hrt hst
    have h1 := hre (σ t) (r t) hst.le hrt
    have h0 := hre (σ 0) (r t) (by simpa only [harg] using hpD.le) hrt
    dsimp only [A]
    rw [max_eq_left hrt,map_sub,← harg]
    rw [←h0,←h1]
    abel
  have hpder := (hF p (hp.trans hbF') ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
    powerFamily (r 0) hr0).deriv
  have hfinal := (hbase.add hevalder).congr_of_eventuallyEq heq.symm
  apply hfinal.congr_deriv
  simp only [zero_add,A,max_eq_left hr0,map_smul]
  rw [hσ0,hpder]

end RadialPower
