import ProjectionFiniteBoundaryEnergyNorm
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
theorem finite_C4_uniform_classical_original_energy_bound {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V,y ∈ Ω ↔ ψ (y 0) < y 1)
    {q : ℝ} (hq : 2 < q) :
    ∃ s > 0,Metric.ball c s ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c s) ∧
      χ c = ψ c ∧ ∃ R > 0,
      (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) ∧
      ∃ r > 0,r < R ∧ ∃ ηb η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ηb ∧ HasCompactSupport ηb ∧
        tsupport ηb ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn ηb (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) r ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) (r/64)) ∧
        ∃ K : Set EuclideanPlane,IsCompact K ∧
          K = euclideanGraphLift χ '' Metric.closedBall (coordinatesToPlane (c,0)) R ∧
          ∃ C > 0,∀ f P : EuclideanPlane → ℝ,ContDiff ℝ 2 f →
            ∀ M : ℝ,0 ≤ M → (∀ y ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
            ProjectionWeak.IsH01Poisson Ω f P →
            ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
            EqOn (graphCutoffProfile Ω χ η P) (P ∘ euclideanGraphLift χ)
              (Metric.ball (coordinatesToPlane (c,0)) (r/64) ∩ HalfPlane) ∧
            ∃ v : EuclideanPlane → ℝ,Continuous v ∧
              (v =ᵐ[volume.restrict (Metric.ball (coordinatesToPlane (c,0)) (r/128) ∩ HalfPlane)]
                (P ∘ euclideanGraphLift χ)) ∧
              ClassicalHalfBallC2Bound q (coordinatesToPlane (c,0)) (r/128) v (C*(M+w12Size hw)) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,C,hC,hCb⟩ :=
    finite_C4_uniform_fullH4_original_energy_norm hΩ hΩb hV hI hψ hc hbase hgraph
  have hc0 : 0 ≤ (coordinatesToPlane (c,0)) 1 := by simp [coordinatesToPlane]
  obtain ⟨A,hA,hAb⟩ := compactH4_uniform_classical_halfBall_bound hq hηc hc0
    (show 0 < r/128 by positivity)
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,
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
  have hsmall : Metric.ball (coordinatesToPlane (c,0)) (r/128) ⊆
      Metric.ball (coordinatesToPlane (c,0)) (r/64) := Metric.ball_subset_ball (by linarith)
  have heae : graphCutoffProfile Ω χ η P =ᵐ[volume.restrict
      (Metric.ball (coordinatesToPlane (c,0)) (r/128) ∩ HalfPlane)] (P ∘ euclideanGraphLift χ) := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.inter hT).measurableSet] with x hx
    exact he ⟨hsmall hx.1,hx.2⟩
  refine ⟨he,v,hcont,hva.trans heae,?_⟩
  simpa only [mul_assoc] using hbound

end RadialPower.ProjectionBoundaryGeometry
