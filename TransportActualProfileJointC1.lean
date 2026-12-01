import TransportPowerProfileJointC1
import TransportFiniteSpatialProfile
import TransportPairEvaluationComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff

namespace RadialPower

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem finitePairFamily_parameter_point_contDiffAt
    (family : ∀ s, RadialShooting.Solution s) {s κ₀ : ℝ}
    (hs : s ∈ finiteMassParameters family) (hκ₀ : 0 < κ₀) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ b < κ₀ ∧
    ∀ p : ℝ × ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Ioc 0 δ,
    ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) ((κ₀+p.1)/ρ) σ,
    ∀ y : Plane,
      ContDiffAt ℝ 1 (fun z : ℝ × Plane =>
        ((powerFamily z.1).u ‖z.2‖, (powerFamily z.1).v ‖z.2‖)) (s+p.2,y) := by
  obtain ⟨D, B, hD, hB, hBκ, hmatch⟩ :=
    ratioBranch_matches_power_family_uniform family hs hκ₀
  let γ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
    fun z => ((Real.sqrt z.1, z.2.1), z.2.2)
  have hγ : ContinuousAt γ 0 :=
    ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd.fst).prodMk continuousAt_snd.snd
  have hγ0 : γ 0 = 0 := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := by
    simpa only [hγ0] using hγ.tendsto
  have hregular := ht.eventually
    (((family s).centeredRatioBranch_contDiffAt hs hκ₀ 1).eventually (by simp))
  obtain ⟨ε, hε, hεreg⟩ := Metric.mem_nhds_iff.mp hregular
  let b := min (B / 2) (min (D / 2) (ε / 2))
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hbB : b ≤ B / 2 := min_le_left _ _
  have hbD : b ≤ D / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hbε : b ≤ ε / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbκ : b < κ₀ := hbB.trans_lt (by linarith)
  refine ⟨min D (ε / 2), b, lt_min hD (by positivity), hb, hbκ, ?_⟩
  intro p hp ρ hρ powerFamily y
  have hp1 : |p.1| ≤ b := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans hp
  have hp2 : |p.2| ≤ b := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans hp
  have hκB : |(κ₀ + p.1) - κ₀| ≤ B := by
    simpa only [add_sub_cancel_left] using
      hp1.trans (hbB.trans (by linarith))
  have hρD : ρ ≤ D := hρ.2.trans (min_le_left _ _)
  have hρε : ρ ≤ ε / 2 := hρ.2.trans (min_le_right _ _)
  have hpD : |p.2| < D :=
    (hp2.trans hbD).trans_lt (by linarith)
  have hpoint : (ρ, p) ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) ε := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by
      simpa only [Real.norm_eq_abs, abs_of_pos hρ.1] using
        hρε.trans_lt (by linarith),
      (hp.trans hbε).trans_lt (by linarith)⟩
  have hbranch : ContDiffAt ℝ 1 ((family s).centeredRatioBranch hs κ₀)
      ((Real.sqrt ρ, p.1), p.2) := hεreg hpoint
  let Bσ : ℝ → ComplexProfilePair := fun σ =>
    (family s).centeredRatioBranch hs κ₀ ((Real.sqrt ρ, p.1), σ - s)
  have harg : (s + p.2) - s = p.2 := by ring
  have hBσ : ContDiffAt ℝ 1 Bσ (s + p.2) := by
    have hbranch' : ContDiffAt ℝ 1 ((family s).centeredRatioBranch hs κ₀)
        ((Real.sqrt ρ, p.1), (s + p.2) - s) := by
      simpa only [harg] using hbranch
    exact hbranch'.comp
      (f := fun σ : ℝ => ((Real.sqrt ρ, p.1), σ - s)) (s + p.2)
      (contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const))
  have hnear : ∀ᶠ σ : ℝ in 𝓝 (s + p.2), |σ - s| < D :=
    (continuousAt_id.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (by
        change |s + p.2 - s| < D
        simpa only [harg] using hpD))
  have hlocal : ∀ᶠ σ : ℝ in 𝓝 (s + p.2),
      ContDiffAt ℝ 1 Bσ σ ∧ |σ - s| < D :=
    (hBσ.eventually (by simp)).and hnear
  obtain ⟨η, hη, hηlocal⟩ := Metric.mem_nhds_iff.mp hlocal
  let U : Set ℝ := Metric.ball (s + p.2) η
  have hU : IsOpen U := Metric.isOpen_ball
  have hσ0U : s + p.2 ∈ U := by
    change s + p.2 ∈ Metric.ball (s + p.2) η
    simpa only [Metric.mem_ball, dist_self] using hη
  have hBU : ContDiffOn ℝ 1 Bσ U := by
    intro σ hσ
    exact (hηlocal hσ).1.contDiffWithinAt
  have hsmall : ∀ σ ∈ U, |σ - s| < D := by
    intro σ hσ
    exact (hηlocal hσ).2
  have hre (σ R : ℝ) (hσ : |σ - s| ≤ D) (hR : 0 ≤ R) :
      (family s).realPairEvaluation hs R (Bσ σ) +
          ((family s).u R, (family s).v R) =
        ((powerFamily σ).u R, (powerFamily σ).v R) := by
    have hid : s + (σ - s) = σ := by ring
    have hh := hmatch (κ₀ + p.1) hκB ρ (σ - s)
      hρ.1 hρD hσ (powerFamily (s + (σ - s))) R hR
    rw [hid] at hh
    apply Prod.ext
    · change weightedProfileReal _ _ R + _ = _
      exact eq_sub_iff_add_eq.mp hh.1
    · change weightedProfileReal _ _ R + _ = _
      exact eq_sub_iff_add_eq.mp hh.2
  have heval : Continuous (fun z : ComplexProfilePair × Plane =>
      (family s).realPairEvaluation hs ‖z.2‖ z.1) := by
    have hh := (realPairEvaluation_joint_continuous (family s) hs).comp
      (continuous_fst.prodMk continuous_snd.norm :
        Continuous (fun z : ComplexProfilePair × Plane => (z.1, ‖z.2‖)))
    simpa only [Function.comp_def, max_eq_left (norm_nonneg _)] using hh
  have hfixed : Continuous (fun x : Plane =>
      ((powerFamily (s + p.2)).u ‖x‖, (powerFamily (s + p.2)).v ‖x‖)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (((powerFamily (s + p.2)).equation_u.radial_hasFDerivAt_massAverage
      (powerFamily (s + p.2)).initial_du x).prodMk
      ((powerFamily (s + p.2)).equation_v.radial_hasFDerivAt_massAverage
        (powerFamily (s + p.2)).initial_dv x)).continuousAt
  have hbase : Continuous (fun x : Plane =>
      ((family s).u ‖x‖, (family s).v ‖x‖)) := by
    have hh := hfixed.sub
      (heval.comp (continuous_const.prodMk continuous_id :
        Continuous (fun x : Plane => (Bσ (s + p.2), x))))
    change Continuous (fun x : Plane =>
      ((powerFamily (s + p.2)).u ‖x‖, (powerFamily (s + p.2)).v ‖x‖) -
        (family s).realPairEvaluation hs ‖x‖ (Bσ (s + p.2))) at hh
    have heq : (fun x : Plane =>
        ((powerFamily (s + p.2)).u ‖x‖, (powerFamily (s + p.2)).v ‖x‖) -
          (family s).realPairEvaluation hs ‖x‖ (Bσ (s + p.2))) =
        (fun x : Plane => ((family s).u ‖x‖, (family s).v ‖x‖)) := by
      funext x
      have hh0 := hre (s + p.2) ‖x‖
        (by simpa only [harg] using hpD.le) (norm_nonneg x)
      rw [← hh0]
      abel
    rw [heq] at hh
    exact hh
  have hBcomp : ContinuousOn (fun z : ℝ × Plane => Bσ z.1) (U ×ˢ univ) :=
    hBU.continuousOn.comp
      (continuous_fst.continuousOn :
        ContinuousOn (fun z : ℝ × Plane => z.1) (U ×ˢ univ))
      (fun (z : ℝ × Plane) hz => hz.1)
  have hBargcont : ContinuousOn
      (fun z : ℝ × Plane => (Bσ z.1, z.2)) (U ×ˢ univ) :=
    hBcomp.prodMk
      (continuous_snd.continuousOn :
        ContinuousOn (fun z : ℝ × Plane => z.2) (U ×ˢ univ))
  have hmodel : ContinuousOn (fun z : ℝ × Plane =>
      (family s).realPairEvaluation hs ‖z.2‖ (Bσ z.1) +
        ((family s).u ‖z.2‖, (family s).v ‖z.2‖)) (U ×ˢ univ) :=
    (heval.comp_continuousOn hBargcont).add
      (hbase.comp
        (continuous_snd : Continuous (fun z : ℝ × Plane => z.2))).continuousOn
  have hc : ContinuousOn (fun z : ℝ × Plane =>
      ((powerFamily z.1).u ‖z.2‖, (powerFamily z.1).v ‖z.2‖))
      (U ×ˢ univ) := by
    apply hmodel.congr
    intro z hz
    exact (hre z.1 ‖z.2‖ (hsmall z.1 hz.1).le (norm_nonneg z.2)).symm
  let d : ℝ × Plane → ℝ × ℝ := fun z =>
    (family s).realPairEvaluation hs ‖z.2‖ (deriv Bσ z.1)
  have hderivB : ContinuousOn (deriv Bσ) U :=
    hBU.continuousOn_deriv_of_isOpen hU (le_refl 1)
  have hd : ContinuousOn d (U ×ˢ univ) := by
    simpa only [d] using
      (realPairEvaluation_comp_continuousOn (family s) hs (deriv Bσ) hderivB)
  have hder : ∀ z ∈ U ×ˢ (univ : Set Plane), HasDerivAt
      (fun σ => ((powerFamily σ).u ‖z.2‖, (powerFamily σ).v ‖z.2‖))
      (d z) z.1 := by
    intro z hz
    have hBz : HasDerivAt Bσ (deriv Bσ z.1) z.1 :=
      ((hηlocal hz.1).1.differentiableAt (by norm_num)).hasDerivAt
    have hmodelder :=
      (((family s).realPairEvaluation hs ‖z.2‖).hasFDerivAt.comp_hasDerivAt
        z.1 hBz).add_const ((family s).u ‖z.2‖, (family s).v ‖z.2‖)
    have heq :
        (fun σ => ((powerFamily σ).u ‖z.2‖, (powerFamily σ).v ‖z.2‖)) =ᶠ[𝓝 z.1]
          (fun σ =>
            (family s).realPairEvaluation hs ‖z.2‖ (Bσ σ) +
              ((family s).u ‖z.2‖, (family s).v ‖z.2‖)) := by
      filter_upwards [hU.mem_nhds hz.1] with σ hσ
      exact (hre σ ‖z.2‖ (hsmall σ hσ).le (norm_nonneg z.2)).symm
    exact hmodelder.congr_of_eventuallyEq heq
  have hκ : 0 < κ₀ + p.1 := by
    have hh := (neg_abs_le p.1).trans (le_refl p.1)
    have habs : |p.1| < κ₀ := hp1.trans_lt hbκ
    linarith
  have hjoint := power_profile_joint_C1_of_parameter_partial
    (one_div_pos.mpr hρ.1) (div_pos hκ hρ.1)
    powerFamily hU d hc hd hder
  exact (hjoint (s + p.2, y) ⟨hσ0U, mem_univ y⟩).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hσ0U, mem_univ y⟩)

end RadialPower
