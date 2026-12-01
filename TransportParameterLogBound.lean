import FiniteExpansionProfileJointFiniteIdentification
import FiniteTailAbsoluteCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff

namespace RadialPower

theorem finite_profile_parameter_log_bound_local
    (family : ∀ s, RadialShooting.Solution s) {s k : ℝ}
    (hs : s ∈ finiteMassParameters family) (hk : 0 < k) :
    ∃ δ b C : ℝ, 0 < δ ∧ 0 < b ∧ 0 < C ∧ b < k ∧
    ∀ p : ℝ × ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Ioc 0 δ,
    ∀ pf : ∀ σ, PowerSolution (1/ρ) ((k+p.1)/ρ) σ, ∀ r ≥ 0,
      let D := deriv (fun σ => ((pf σ).u r,(pf σ).v r)) (s+p.2)
      |D.1|+|D.2| ≤ C*radialLogWeight r := by
  obtain ⟨δ₀, b₀, hδ₀, hb₀, hb₀k, hid⟩ :=
    finitePairFamily_joint_hasDerivAt_from_ratioBranch family hs hk
  let F := (family s).centeredRatioBranch hs k
  let Q := lastParameterPartial F
  let γ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
    fun z => ((Real.sqrt z.1, z.2.1), z.2.2)
  have hQ : ContinuousAt Q 0 := by
    exact (lastParameterPartial_contDiffAt 0
      ((family s).centeredRatioBranch_contDiffAt hs hk 1)).continuousAt
  have hγ : ContinuousAt γ 0 :=
    ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd.fst).prodMk continuousAt_snd.snd
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hcomp : ContinuousAt (fun z => Q (γ z)) 0 := by
    have hQx : ContinuousAt Q (γ 0) := by
      simpa only [hγ0] using hQ
    exact ContinuousAt.comp (f := γ) (x := (0 : ℝ × (ℝ × ℝ))) hQx hγ
  let K : ℝ := ‖Q 0‖ + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hlocal : ∀ᶠ z in 𝓝 (0 : ℝ × (ℝ × ℝ)), ‖Q (γ z)‖ < K := by
    have hh := hcomp.norm.tendsto.eventually
      (Iio_mem_nhds (show ‖Q (γ 0)‖ < K by
        simp only [hγ0]
        dsimp [K]
        linarith))
    exact hh
  obtain ⟨ε, hε, hεbound⟩ := Metric.mem_nhds_iff.mp hlocal
  obtain ⟨M, hM, hweight⟩ := (family s).global_weight_log_constant hs
  let δ : ℝ := min δ₀ (ε / 2)
  let b : ℝ := min b₀ (ε / 2)
  let C : ℝ := 2 * M * K
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hb : 0 < b := lt_min hb₀ (by positivity)
  have hMpos : 0 < M := by linarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨δ, b, C, hδ, hb, hC,
    (min_le_left b₀ (ε / 2)).trans_lt hb₀k, ?_⟩
  intro p hp ρ hρ pf r hr
  have hp₀ : ‖p‖ ≤ b₀ := hp.trans (min_le_left _ _)
  have hρ₀ : ρ ∈ Ioc 0 δ₀ :=
    ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩
  have hpoint : (ρ, p) ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) ε := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    constructor
    · have hh : ρ ≤ ε / 2 := hρ.2.trans (min_le_right _ _)
      simpa only [Real.norm_eq_abs, abs_of_pos hρ.1] using
        hh.trans_lt (by linarith)
    · exact (hp.trans (min_le_right _ _)).trans_lt (by linarith)
  have hq : ‖Q ((Real.sqrt ρ, p.1), p.2)‖ ≤ K :=
    (hεbound hpoint).le
  let y : ComplexProfilePair := Q ((Real.sqrt ρ, p.1), p.2)
  have hy : ‖y‖ ≤ K := hq
  have hder :
      deriv (fun σ => ((pf σ).u r, (pf σ).v r)) (s + p.2) =
        (family s).realPairEvaluation hs r y :=
    (hid p hp₀ ρ hρ₀ pf r hr).deriv
  dsimp only
  rw [hder, Solution.realPairEvaluation_apply]
  have hu := weightedProfileReal_bound
    ((family s).complexPotentialDataU hs) y.1 hr
  have hv := weightedProfileReal_bound
    ((family s).complexPotentialDataV hs) y.2 hr
  change |weightedProfileReal ((family s).complexPotentialDataU hs) y.1 r| ≤
    globalLogWeight (family s).sourceMajorant r * ‖y.1‖ at hu
  change |weightedProfileReal ((family s).complexPotentialDataV hs) y.2 r| ≤
    globalLogWeight (family s).sourceMajorant r * ‖y.2‖ at hv
  have hW : 0 ≤ globalLogWeight (family s).sourceMajorant r :=
    (globalLogWeight_pos (family s).sourceMajorant hr).le
  have huK : ‖y.1‖ ≤ K := (norm_fst_le y).trans hy
  have hvK : ‖y.2‖ ≤ K := (norm_snd_le y).trans hy
  have hu' :
      |weightedProfileReal ((family s).complexPotentialDataU hs) y.1 r| ≤
        (M * radialLogWeight r) * K :=
    hu.trans ((mul_le_mul_of_nonneg_left huK hW).trans
      (mul_le_mul_of_nonneg_right (hweight r hr) hK.le))
  have hv' :
      |weightedProfileReal ((family s).complexPotentialDataV hs) y.2 r| ≤
        (M * radialLogWeight r) * K :=
    hv.trans ((mul_le_mul_of_nonneg_left hvK hW).trans
      (mul_le_mul_of_nonneg_right (hweight r hr) hK.le))
  calc
    |weightedProfileReal ((family s).complexPotentialDataU hs) y.1 r| +
        |weightedProfileReal ((family s).complexPotentialDataV hs) y.2 r| ≤
        (M * radialLogWeight r) * K + (M * radialLogWeight r) * K :=
      add_le_add hu' hv'
    _ = C * radialLogWeight r := by dsimp [C]; ring

end RadialPower
