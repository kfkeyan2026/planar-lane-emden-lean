import ProjectionLocalGraphEnergyNorm
import ProjectionClassicalHalfBallBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- All genuine Sobolev sizes needed by the classical H4-to-C2 Holder bridge
are bounded by original forcing jets and the original-domain actual W1 size. No transformed norm is an input. -/
theorem local_graph_uniform_classical_original_energy_bound {Ω : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {c0 : EuclideanPlane} {R : ℝ} (hR : 0<R)
    (hlocal : ∀ x∈Metric.ball c0 R,x∈euclideanGraphLift χ ⁻¹' Ω ↔ x∈HalfPlane)
    (hc0 : 0≤c0 1)
    {q : ℝ} (hq : 2 < q) :
    ∃ r > 0,r < R ∧ ∃ ηb η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ηb ∧ HasCompactSupport ηb ∧
        tsupport ηb ⊆ Metric.ball c0 R ∧
        EqOn ηb (fun _ => 1) (Metric.ball c0 r) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball c0 r ∧
        EqOn η (fun _ => 1) (Metric.ball c0 (r/64)) ∧
        ∃ K : Set EuclideanPlane,IsCompact K ∧
          K = euclideanGraphLift χ '' Metric.closedBall c0 R ∧
          ∃ C > 0,∀ f P : EuclideanPlane → ℝ,ContDiff ℝ 2 f →
            ∀ M : ℝ,0 ≤ M → (∀ y ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
            ProjectionWeak.IsH01Poisson Ω f P →
            ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
            EqOn (graphCutoffProfile Ω χ η P) (P ∘ euclideanGraphLift χ)
              (Metric.ball c0 (r/64) ∩ HalfPlane) ∧
            ∃ v : EuclideanPlane → ℝ,Continuous v ∧
              (v =ᵐ[volume.restrict (Metric.ball c0 (r/128) ∩ HalfPlane)]
                (P ∘ euclideanGraphLift χ)) ∧
              ClassicalHalfBallC2Bound q c0 (r/128) v (C*(M+w12Size hw)) := by
  obtain ⟨r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,C,hC,hCb⟩ :=
    local_graph_uniform_fullH4_original_energy_norm hΩ hΩb hχ hχc hR hlocal
  obtain ⟨A,hA,hAb⟩ := compactH4_uniform_classical_halfBall_bound hq hηc hc0
    (show 0 < r/128 by positivity)
  refine ⟨r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,A*C,by positivity,?_⟩
  intro f P hf M hM hb hP hw
  obtain ⟨he,wv,wd,wdd,wddd,hv,hg,hH⟩ := hCb f P hf M hM hb hP hw
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hN : 0 ≤ C*(M+w12Size hw) := mul_nonneg hC.le (add_nonneg hM (w12Size_nonneg hw))
  have hsupp : graphCutoffProfile Ω χ η P =ᵐ[volume.restrict HalfPlane]
      (tsupport η).indicator (graphCutoffProfile Ω χ η P) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      simp only [graphCutoffProfile,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  obtain ⟨v,hcont,hva,hbound⟩ := hAb wv wd wdd wddd (C*(M+w12Size hw)) hN hv hg hH hsupp
  have hsmall : Metric.ball c0 (r/128) ⊆
      Metric.ball c0 (r/64) := Metric.ball_subset_ball (by linarith)
  have heae : graphCutoffProfile Ω χ η P =ᵐ[volume.restrict
      (Metric.ball c0 (r/128) ∩ HalfPlane)] (P ∘ euclideanGraphLift χ) := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.inter hT).measurableSet] with x hx
    exact he ⟨hsmall hx.1,hx.2⟩
  refine ⟨he,v,hcont,hva.trans heae,?_⟩
  simpa only [mul_assoc] using hbound

end RadialPower.ProjectionBoundaryGeometry
