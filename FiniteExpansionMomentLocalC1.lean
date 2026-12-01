import FiniteExpansionMomentFiniteUniform
import FiniteExpansionCompactRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def momentC1Remainder (family : ∀ s, RadialShooting.Solution s) (p : ℝ×ℝ) (ρ : ℝ) : ℝ :=
  ‖finiteMomentMap ρ p.1 p.2-(family p.2).entireMomentTuple-
      ρ • correctorMomentFamily family p.1 p.2‖+
    ‖deriv (finiteMomentMap ρ p.1) p.2-deriv (fun σ => (family σ).entireMomentTuple) p.2-
      ρ • deriv (correctorMomentFamily family p.1) p.2‖

/-- Genuine common local C1 remainder for the literal finite moment map,
with no ratio-dependent reciprocal cutoff hidden in the conclusion. -/
theorem finite_moment_C1_remainder_local
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ p : ℝ×ℝ in 𝓝 (κ₀,s), ∀ ρ ∈ Ioc 0 δ,
      DifferentiableAt ℝ (finiteMomentMap ρ p.1) p.2 ∧
      momentC1Remainder family p ρ ≤ C*ρ^2 := by
  obtain ⟨δ,hδ,hfinite⟩ := finiteMomentMap_joint_value_derivative family hs hκ₀
  obtain ⟨bv,Cv,hbv,hCv,hvalue⟩ := (family s).centeredRatioMoments_uniform_remainder hs hκ₀
  obtain ⟨bd,Cd,hbd,hCd,hderiv⟩ := (family s).centeredRatioMoments_uniform_central_remainder hs hκ₀
  have hlocal : ∀ᶠ p : ℝ×ℝ in 𝓝 0, ∀ ρ ∈ Ioc 0 (min δ (min (bv^2) (bd^2))),
      DifferentiableAt ℝ (finiteMomentMap ρ (κ₀+p.1)) (s+p.2) ∧
      momentC1Remainder family (κ₀+p.1,s+p.2) ρ ≤ (Cv+Cd)*ρ^2 := by
    filter_upwards [hfinite,shiftedRatioMoments_joint_first_jet_matches_family family hs hκ₀,
      shiftedRatioMoments_joint_central_jet_matches_family family hs hκ₀,
      Metric.ball_mem_nhds (0:ℝ×ℝ) (lt_min hbv hbd)] with p hfin hzero hcentral hp
    rw [Metric.mem_ball,dist_zero_right] at hp
    have hpv : ‖p‖ ≤ bv := hp.le.trans (min_le_left _ _)
    have hpd : ‖p‖ ≤ bd := hp.le.trans (min_le_right _ _)
    intro ρ hρ
    have hρδ : ρ ≤ δ := hρ.2.trans (min_le_left _ _)
    have hρv : ρ ≤ bv^2 := (hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hρd : ρ ≤ bd^2 := (hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hactual := hfin ρ ⟨hρ.1,hρδ⟩
    have hv := hvalue p hpv ρ ⟨hρ.1.le,hρv⟩
    have hd := hderiv p hpd ρ ⟨hρ.1.le,hρd⟩
    change ‖(family s).ratioBranchMoments hs (κ₀+p.1) (Real.sqrt ρ,p.2)-
      (family s).ratioBranchMoments hs (κ₀+p.1) (0,p.2)-
      ρ • (family s).shiftedRatioMomentCoefficient hs (κ₀+p.1) p.2‖ ≤ Cv*ρ^2 at hv
    rw [hzero.1,hzero.2] at hv
    have hactualValue := hactual.1
    change (family s).ratioBranchMoments hs (κ₀+p.1) (Real.sqrt ρ,p.2)=
      finiteMomentMap ρ (κ₀+p.1) (s+p.2) at hactualValue
    rw [hactualValue] at hv
    rw [←hactual.2.deriv,←hcentral.1,←hcentral.2] at hd
    refine ⟨hactual.2.differentiableAt,?_⟩
    exact (add_le_add hv hd).trans_eq (by ring)
  refine ⟨min δ (min (bv^2) (bd^2)),Cv+Cd,
    lt_min hδ (lt_min (sq_pos_of_pos hbv) (sq_pos_of_pos hbd)),add_pos hCv hCd,?_⟩
  have ht : Tendsto (fun p : ℝ×ℝ => (p.1-κ₀,p.2-s)) (𝓝 (κ₀,s)) (𝓝 0) := by
    convert! (((continuousAt_fst.sub continuousAt_const).prodMk
      (continuousAt_snd.sub continuousAt_const) :
      ContinuousAt (fun p : ℝ×ℝ => (p.1-κ₀,p.2-s)) (κ₀,s)).tendsto) using 1
    simp [Prod.zero_eq_mk]
  filter_upwards [ht.eventually hlocal] with p hp
  simpa only [add_sub_cancel] using hp

end RadialPower

#print axioms RadialPower.finite_moment_C1_remainder_local
