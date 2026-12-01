import GreenQuotientInfimum
import GreenQuotientTrialNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_trial_representatives {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] {f : E → ℝ} (hf : MemLp f ∞ (volume.restrict Ω)) :
    ((linftyInclusion (volume.restrict Ω) r (hf.toLp f) : E → ℝ) =ᵐ[volume.restrict Ω] f) ∧
    ((boundedGreenToLp hΩ hb hg s (hf.toLp f) : E → ℝ) =ᵐ[volume.restrict Ω]
      boundedDirichletRep hΩ hb hg f hf) := by
  refine ⟨(linftyInclusion_coeFn _ r _).trans hf.coeFn_toLp,?_⟩
  have he := closedDatumLpOperator_coeFn hΩ s (boundedGreenOperator hΩ hb hg (hf.toLp f))
  filter_upwards [he,self_mem_ae_restrict hΩ.measurableSet] with x hx hxΩ
  rw [closedDatumExtension_apply _ x (subset_closure hxΩ)] at hx
  exact hx.trans (boundedGreenOperator_representation hΩ hb hg hf ⟨x,subset_closure hxΩ⟩)

/-- The normalized exponential-ball trial is a genuine nonzero element of
the complete source space. Its image is the same actual Dirichlet solution
used in the Newton comparison, so the original full-space infimum obeys
the sharp trial upper bound. -/
theorem greenQuotient_actual_trial_upper {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {c : E} {R r s σ : ℝ}
    (hR : 0 < R) (hr : 1 ≤ r) (hs : 1 ≤ s) (hσ : 0 < σ)
    (hσeq : σ = 1-1/r+1/s) (hinside : closedBall c (4*R) ⊆ Ω)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (hbound : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg (ENNReal.ofReal s) f‖ ≤
        C * ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) f‖) :
    (∃f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω), f ≠ 0) ∧
      greenQuotient hΩ hb hg (ENNReal.ofReal r) (ENNReal.ofReal s) ≤
        4*Real.pi*Real.exp 1*σ*(Real.pi*R^2)^(-σ) := by
  let ε := R*Real.exp (-(1/(2*σ)))
  let f := normalizedBallSource c ε
  have hf : MemLp f ∞ (volume.restrict Ω) := normalizedBallSource_memLp_top c ε Ω
  let g := hf.toLp f
  let u := boundedDirichletRep hΩ hb hg f hf
  obtain ⟨heF,heU⟩ := bounded_trial_representatives hΩ hb hg
    (ENNReal.ofReal r) (ENNReal.ofReal s) hf
  have hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω) :=
    (memLp_congr_ae heU).mp (Lp.memLp _)
  have hspec := boundedDirichletRep_spec hΩ hb hg f hf
  have htrial := actual_exponential_ball_trial_quotient hΩ hb hR
    (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hs) hσ hσeq hinside
    hspec.2.1 (hspec.1.mono subset_closure) hspec.1.continuousOn hspec.2.2.1 hu
  have hnF : ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) g‖ =
      (eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae heF]
  have hnU : ‖boundedGreenToLp hΩ hb hg (ENNReal.ofReal s) g‖ =
      (eLpNorm u (ENNReal.ofReal s) (volume.restrict Ω)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae heU]
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεR : ε ≤ R := by
    dsimp [ε]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ 1/(2*σ)))) hR.le
  have hsub : ball c ε ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hinside
  have hne : linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) g ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hnF]
    change 0 < (eLpNorm (normalizedBallSource c ε) (ENNReal.ofReal r) _).toReal
    rw [normalizedBallSource_realLpNorm hε (zero_lt_one.trans_le hr) hsub]
    positivity
  refine ⟨⟨_,hne⟩,?_⟩
  apply (greenQuotient_le_bounded_trial hΩ hb hg (ENNReal.ofReal r)
    (ENNReal.ofReal s) ENNReal.ofReal_ne_top hbound g hne).trans
  rw [hnF,hnU]
  exact htrial.2

end PlanarPDE.GreenQuotient
