import FiniteExpansionProfileJointCentralIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- A common positive physical-parameter cutoff identifies genuine initial
derivatives of every finite-power family throughout a closed ratio/shift box. -/
theorem finitePairFamily_joint_hasDerivAt_from_ratioBranch
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ b < κ₀ ∧
      ∀ p : ℝ×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Ioc 0 δ,
      ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) ((κ₀+p.1)/ρ) σ, ∀ r ≥ 0,
      HasDerivAt (fun σ => ((powerFamily σ).u r,(powerFamily σ).v r))
        ((family s).realPairEvaluation hs r
          (lastParameterPartial ((family s).centeredRatioBranch hs κ₀)
            ((Real.sqrt ρ,p.1),p.2))) (s+p.2) := by
  obtain ⟨D,B,hD,hB,hBκ,hmatch⟩ := ratioBranch_matches_power_family_uniform family hs hκ₀
  let γ : ℝ×(ℝ×ℝ) → (ℝ×ℝ)×ℝ := fun z => ((Real.sqrt z.1,z.2.1),z.2.2)
  have hγ : ContinuousAt γ 0 :=
    ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd.fst).prodMk continuousAt_snd.snd
  have hγ0 : γ 0=0 := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := by simpa only [hγ0] using hγ.tendsto
  have hregular := ht.eventually
    (((family s).centeredRatioBranch_contDiffAt hs hκ₀ 1).eventually (by simp))
  obtain ⟨ε,hε,hεreg⟩ := Metric.mem_nhds_iff.mp hregular
  let b := min (B/2) (min (D/2) (ε/2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbB : b ≤ B/2 := min_le_left _ _
  have hbD : b ≤ D/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbε : b ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min D (ε/2),b,lt_min hD (by positivity),hb,
    hbB.trans_lt (by linarith),?_⟩
  intro p hp ρ hρ powerFamily r hr
  have hp1 : |p.1| ≤ b := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans hp
  have hp2 : |p.2| ≤ b := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans hp
  have hkB : |(κ₀+p.1)-κ₀| ≤ B := by
    have hh : |p.1| ≤ B := hp1.trans (hbB.trans (by linarith))
    simpa only [add_sub_cancel_left] using hh
  have hρD : ρ ≤ D := hρ.2.trans (min_le_left _ _)
  have hρε : ρ ≤ ε/2 := hρ.2.trans (min_le_right _ _)
  have hpoint : (ρ,p) ∈ Metric.ball (0:ℝ×(ℝ×ℝ)) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨by simpa only [Real.norm_eq_abs,abs_of_pos hρ.1] using
      hρε.trans_lt (by linarith), (hp.trans hbε).trans_lt (by linarith)⟩
  have hreg : ContDiffAt ℝ 1 ((family s).centeredRatioBranch hs κ₀)
      ((Real.sqrt ρ,p.1),p.2) := hεreg hpoint
  have hc : ContDiffAt ℝ 1 (fun τ =>
      (family s).centeredRatioBranch hs κ₀ ((Real.sqrt ρ,p.1),τ)) p.2 :=
    hreg.comp (f := fun τ : ℝ => ((Real.sqrt ρ,p.1),τ)) p.2
      (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasDerivAt (fun τ =>
      (family s).centeredRatioBranch hs κ₀ ((Real.sqrt ρ,p.1),τ))
      (lastParameterPartial ((family s).centeredRatioBranch hs κ₀)
        ((Real.sqrt ρ,p.1),p.2)) p.2 :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have hp2D : |p.2| < D := (hp2.trans hbD).trans_lt (by linarith)
  have hsmall : ∀ᶠ τ : ℝ in 𝓝 p.2, |τ| < D :=
    continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hp2D)
  have he : (fun τ => (family s).realPairEvaluation hs r
        ((family s).centeredRatioBranch hs κ₀ ((Real.sqrt ρ,p.1),τ))+
        ((family s).u r,(family s).v r))
      =ᶠ[𝓝 p.2] (fun τ => ((powerFamily (s+τ)).u r,(powerFamily (s+τ)).v r)) := by
    filter_upwards [hsmall] with τ hτ
    have hh := hmatch (κ₀+p.1) hkB ρ τ hρ.1 hρD hτ.le (powerFamily (s+τ)) r hr
    rw [Solution.realPairEvaluation_apply]
    apply Prod.ext
    · change weightedProfileReal _ (((family s).ratioSquaredBranch hs (κ₀+p.1) (Real.sqrt ρ,τ)).1) r+
        (family s).u r=(powerFamily (s+τ)).u r
      rw [hh.1]
      ring
    · change weightedProfileReal _ (((family s).ratioSquaredBranch hs (κ₀+p.1) (Real.sqrt ρ,τ)).2) r+
        (family s).v r=(powerFamily (s+τ)).v r
      rw [hh.2]
      ring
  have hshift := ((((family s).realPairEvaluation hs r).hasFDerivAt.comp_hasDerivAt p.2 hd).add_const
    ((family s).u r,(family s).v r)).congr_of_eventuallyEq he.symm
  have heq : s+p.2-s=p.2 := by ring
  rw [←heq] at hshift
  convert! hshift.comp_sub_const (s+p.2) s using 1
  · funext σ
    rw [show s+(σ-s)=σ by ring]
  · rw [heq]

end RadialPower

#print axioms RadialPower.finitePairFamily_joint_hasDerivAt_from_ratioBranch
