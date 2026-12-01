import PaperC2PhysicalHigher
import PaperOAIHalfBallExtension
import ProjectionClassicalDomainPatch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff

namespace RadialPower.ProjectedLinear

open ProjectionBoundaryRegularity ProjectionBoundaryGeometry ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Almost-everywhere agreement in an open half-ball gives agreement on its
closure for continuous representatives. The graph chart returns this
agreement to the original closed domain. -/
theorem graph_ambient_C1_returns_closed_patch
    (e : E ≃ₗᵢ[ℝ] E) (a : E) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    {Ω : Set E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R)
    (hdom : ∀ z ∈ ball (0 : E) R,
      orientedGraphChart e a (hχ.of_le (by norm_num)) z ∈ Ω ↔ z ∈ HP)
    {P v : E → ℝ} (hP : ContinuousOn P (closure Ω))
    (hv : ContDiff ℝ 1 v)
    (hae : v =ᵐ[volume.restrict (ball (0 : E) ρ ∩ HP)]
      P ∘ orientedGraphChart e a (hχ.of_le (by norm_num))) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧
      EqOn g P
        (closure Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) ''
          ball (0 : E) ρ)) := by
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  let A : Set E := ball 0 ρ ∩ HP
  let K : Set E := closedBall 0 ρ ∩ {z : E | 0 ≤ z 1}
  have hc : 0 ≤ (0 : E) 1 := by simp
  obtain ⟨hA, _, hclosure, _⟩ := halfBall_geometry hc hρ
  have hAK : A ⊆ K := by
    intro z hz
    exact ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hcl : closure A = K := hclosure
  have hside {z : E} (hz : z ∈ ball (0 : E) R) :
      T z ∈ closure Ω ↔ 0 ≤ z 1 :=
    chart_closed_domain_iff T hc hR hdom hz
  have hTK : MapsTo T K (closure Ω) := by
    intro z hz
    exact (hside (closedBall_subset_ball hρR hz.1)).2 hz.2
  have hPc : ContinuousOn (P ∘ T) K :=
    hP.comp T.continuous.continuousOn hTK
  have heqOpen : EqOn v (P ∘ T) A :=
    Measure.eqOn_open_of_ae_eq hae hA hv.continuous.continuousOn (hPc.mono hAK)
  have heqClosed : EqOn v (P ∘ T) K :=
    heqOpen.of_subset_closure hv.continuous.continuousOn hPc hAK (by rw [hcl])
  have hTinv : ContDiff ℝ 1 T.symm :=
    (orientedGraphChart_contDiff e a hχ).2.of_le (by norm_num)
  refine ⟨v ∘ T.symm, hv.comp hTinv, ?_⟩
  change EqOn (v ∘ T.symm) P (closure Ω ∩ T '' ball (0 : E) ρ)
  rintro y ⟨hy, z, hz, rfl⟩
  have hzK : z ∈ K :=
    ⟨ball_subset_closedBall hz, (hside (ball_subset_ball hρR.le hz)).1 hy⟩
  simpa only [Function.comp_apply, T.symm_apply_apply] using heqClosed hzK

/-- Each original `C²` graph boundary point has a fixed open physical
neighborhood on whose intersection with the closed domain every continuous
actual Dirichlet Poisson solution with `L²` and `L⁴` data agrees with an
ambient `C¹` function. -/
theorem C2GraphBoundaryAt_rough_poisson_patch_C1
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E}
    (hx : PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
        MemLp f 4 (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P →
        ContinuousOn P (closure Ω) →
        ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ EqOn g P (closure Ω ∩ U) := by
  let : Fact (1 ≤ ((2 * 2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨δ, hδ, _, hcore⟩ :=
    PlanarArxiv.BoundaryGeometry.nested_cutoff_small_slope_rough_poisson_even
      2 (by decide)
  obtain ⟨e, χ, hχ, hχc, hslope, _, _, hcenter, R, hR, hdom⟩ :=
    PlanarArxiv.BoundaryGeometry.finite_C2_small_slope_chart hx hδ
  let T := orientedGraphChart e x (hχ.of_le (by norm_num))
  let S := (Rigid.chart e x) ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage (Rigid.chart e x).continuous
  have hhalf : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  have hside (z : E) (hz : z ∈ ball (0 : E) R) :
      z ∈ euclideanGraphLift χ ⁻¹' S ↔ z ∈ HP :=
    hdom z hz

  let β₀ : ContDiffBump (0 : E) :=
    ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  let β₁ : ContDiffBump (0 : E) :=
    ⟨R / 4, R / 3, by positivity, by linarith⟩
  let D : Set E := ball 0 (R / 2) ∩ HP
  have hD : IsOpen D := isOpen_ball.inter hhalf
  have hDH : D ⊆ HP := fun _ hz => hz.2
  have hmid : ball (0 : E) (R / 2) ⊆ ball 0 R :=
    ball_subset_ball (by linarith)
  have hDS : D ⊆ euclideanGraphLift χ ⁻¹' S :=
    fun z hz => (hside z (hmid hz.1)).2 hz.2
  have hβ₀s : tsupport (β₀ : E → ℝ) ⊆ ball 0 R := by
    rw [β₀.tsupport_eq]
    exact closedBall_subset_ball (show 3 * R / 4 < R by linarith)
  have hβ₁mid : tsupport (β₁ : E → ℝ) ⊆ ball 0 (R / 2) := by
    rw [β₁.tsupport_eq]
    exact closedBall_subset_ball (show R / 3 < R / 2 by linarith)
  have hβ₁s : tsupport (β₁ : E → ℝ) ⊆ ball 0 R :=
    hβ₁mid.trans hmid
  have hnest : tsupport (β₁ : E → ℝ) ∩ HP ⊆ D :=
    fun _ hz => ⟨hβ₁mid hz.1, hz.2⟩
  have hβ₀one : EqOn (β₀ : E → ℝ) (fun _ => 1) D := by
    intro z hz
    exact β₀.one_of_mem_closedBall (ball_subset_closedBall hz.1)
  have hβ₁one : EqOn (β₁ : E → ℝ) (fun _ => 1) (ball 0 (R / 4)) := by
    intro z hz
    exact β₁.one_of_mem_closedBall (ball_subset_closedBall hz)

  have hρ : 0 < R / 16 := by positivity
  refine ⟨T '' ball 0 (R / 16), T.isOpenMap _ isOpen_ball,
    ⟨0, mem_ball_self hρ, hcenter⟩, ?_⟩
  intro f P hf₂ hf₄ hP hPc
  have hq : ((2 * 2 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  have hfq : MemLp f (↑(2 * 2 : ℕ) : ℝ≥0∞) (volume.restrict Ω) :=
    hq.symm ▸ hf₄
  obtain ⟨w₁, hw₁⟩ :=
    hcore hS hχ hχc hslope
      β₀.contDiff β₀.hasCompactSupport β₁.contDiff β₁.hasCompactSupport
      (fun z hz => hside z (hβ₀s hz))
      (fun z hz => hside z (hβ₁s hz))
      hD hDS hDH hnest hβ₀one
      (f := f ∘ Rigid.chart e x) (P := P ∘ Rigid.chart e x)
      (hf₂.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e x Ω))
      (hfq.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e x Ω))
      (Rigid.isH01Poisson_comp_chart e x hΩ hP)
  have hqReal : ((2 * 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by
    rw [← ENNReal.ofReal_natCast]
    norm_num
  have hw₁' : SecondWitnessAtExponent (ENNReal.ofReal (4 : ℝ)) w₁ :=
    hqReal ▸ hw₁
  obtain ⟨v, _, hv, _, hvae, _, _⟩ :=
    PlanarArxiv.OAIBoundary.actual_second_witness_ambient_C1
      (p := 4) (r := R / 4) (by norm_num) (by positivity) w₁ hw₁'

  have hrad : R / 4 / 2 = R / 8 := by ring
  rw [hrad] at hvae
  have hcut :
      (fun z => β₁ z * (euclideanGraphLift χ ⁻¹' S).indicator
        ((P ∘ Rigid.chart e x) ∘ euclideanGraphLift χ) z)
        =ᵐ[volume.restrict (ball (0 : E) (R / 8) ∩ HP)] P ∘ T := by
    filter_upwards [ae_restrict_mem (isOpen_ball.inter hhalf).measurableSet]
      with z hz
    have hz₁ : z ∈ ball (0 : E) (R / 4) :=
      ball_subset_ball (by linarith) hz.1
    have hzS : z ∈ euclideanGraphLift χ ⁻¹' S :=
      (hside z (ball_subset_ball (by linarith) hz₁)).2 hz.2
    change β₁ z * (euclideanGraphLift χ ⁻¹' S).indicator
      ((P ∘ Rigid.chart e x) ∘ euclideanGraphLift χ) z = P (T z)
    rw [hβ₁one hz₁, indicator_of_mem hzS, one_mul]
    rfl
  have hsub : ball (0 : E) (R / 16) ∩ HP ⊆ ball 0 (R / 8) ∩ HP :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  exact graph_ambient_C1_returns_closed_patch e x hχ hR hρ
    (by linarith) hdom hPc hv
    (ae_restrict_of_ae_restrict_of_subset hsub (hvae.trans hcut))

end RadialPower.ProjectedLinear
