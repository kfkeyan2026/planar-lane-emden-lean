import PaperC2RoughHigher
import PaperC2SmallSlope
import LinearPhysicalHigherExponent
import LinearRigidRoughH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal ContDiff

namespace RadialPower.ProjectedLinear

open ProjectionBoundaryRegularity ProjectionBoundaryGeometry ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Two nested cutoffs give a higher second-derivative witness for the
original Poisson solution on a fixed physical graph patch. -/
theorem physical_C2_rough_poisson_patch_even (n : ℕ) (hn : 2 ≤ n)
    [Fact (1 ≤ ((2 * n : ℕ) : ℝ≥0∞))] :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (e : E ≃ₗᵢ[ℝ] E) (a : E) {Ω : Set E}, IsOpen Ω →
      ∀ {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ), HasCompactSupport χ →
      (∀ t, |deriv χ t| ≤ δ) →
      ∀ {c₀ : E} {R : ℝ}, 0 < R →
      (∀ z ∈ ball c₀ R,
        orientedGraphChart e a (hχ.of_le (by norm_num)) z ∈ Ω ↔ z ∈ HP) →
      ∃ U : Set E, IsOpen U ∧
        orientedGraphChart e a (hχ.of_le (by norm_num)) c₀ ∈ U ∧
        ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
          MemLp f (2 * n : ℕ) (volume.restrict Ω) →
          ProjectionWeak.IsH01Poisson Ω f P →
          ∃ wP : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U),
            SecondWitnessAtExponent (2 * n : ℕ) wP := by
  obtain ⟨δ, hδ, hδle, hcore⟩ :=
    PlanarArxiv.BoundaryGeometry.nested_cutoff_small_slope_rough_poisson_even n hn
  refine ⟨δ, hδ, hδle, ?_⟩
  intro e a Ω hΩ χ hχ hχc hslope c₀ R hR hdom
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  let S := (Rigid.chart e a) ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage (Rigid.chart e a).continuous
  have hhalf : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  have hside (z : E) (hz : z ∈ ball c₀ R) :
      z ∈ euclideanGraphLift χ ⁻¹' S ↔ z ∈ HP :=
    hdom z hz

  let β₀ : ContDiffBump c₀ :=
    ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  let β₁ : ContDiffBump c₀ :=
    ⟨R / 4, R / 3, by positivity, by linarith⟩
  let D : Set E := ball c₀ (R / 2) ∩ HP
  have hD : IsOpen D := isOpen_ball.inter hhalf
  have hDH : D ⊆ HP := fun _ hz => hz.2
  have hmid : ball c₀ (R / 2) ⊆ ball c₀ R :=
    ball_subset_ball (by linarith)
  have hDS : D ⊆ euclideanGraphLift χ ⁻¹' S :=
    fun z hz => (hside z (hmid hz.1)).2 hz.2
  have hβ₀s : tsupport (β₀ : E → ℝ) ⊆ ball c₀ R := by
    rw [β₀.tsupport_eq]
    exact closedBall_subset_ball (show 3 * R / 4 < R by linarith)
  have hβ₁mid : tsupport (β₁ : E → ℝ) ⊆ ball c₀ (R / 2) := by
    rw [β₁.tsupport_eq]
    exact closedBall_subset_ball (show R / 3 < R / 2 by linarith)
  have hβ₁s : tsupport (β₁ : E → ℝ) ⊆ ball c₀ R :=
    hβ₁mid.trans hmid
  have hnest : tsupport (β₁ : E → ℝ) ∩ HP ⊆ D :=
    fun _ hz => ⟨hβ₁mid hz.1, hz.2⟩
  have hβ₀one : EqOn (β₀ : E → ℝ) (fun _ => 1) D := by
    intro z hz
    exact β₀.one_of_mem_closedBall (ball_subset_closedBall hz.1)
  have hβ₁one : EqOn (β₁ : E → ℝ) (fun _ => 1) (ball c₀ (R / 4)) := by
    intro z hz
    exact β₁.one_of_mem_closedBall (ball_subset_closedBall hz)

  refine ⟨T '' ball c₀ (R / 4), T.isOpenMap _ isOpen_ball,
    ⟨c₀, mem_ball_self (by positivity : 0 < R / 4), rfl⟩, ?_⟩
  intro f P hf₂ hfq hP
  obtain ⟨w₁, hw₁⟩ :=
    hcore hS hχ hχc hslope
      β₀.contDiff β₀.hasCompactSupport β₁.contDiff β₁.hasCompactSupport
      (fun z hz => hside z (hβ₀s hz))
      (fun z hz => hside z (hβ₁s hz))
      hD hDS hDH hnest hβ₀one
      (f := f ∘ Rigid.chart e a) (P := P ∘ Rigid.chart e a)
      (hf₂.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e a Ω))
      (hfq.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e a Ω))
      (Rigid.isH01Poisson_comp_chart e a hΩ hP)
  have hrR : R / 4 ≤ R := by linarith
  apply graph_higher_returns_original_patch e a hΩ hχ hχc hrR hdom w₁ hw₁
  intro z hz
  change β₁ z * (euclideanGraphLift χ ⁻¹' S).indicator
    ((P ∘ Rigid.chart e a) ∘ euclideanGraphLift χ) z = P (T z)
  have hzS : z ∈ euclideanGraphLift χ ⁻¹' S :=
    (hside z (ball_subset_ball hrR hz.1)).2 hz.2
  rw [hβ₁one hz.1, indicator_of_mem hzS, one_mul]
  rfl

/-- A `C²` graph boundary point has a fixed physical neighborhood on which
every actual Dirichlet Poisson solution with the stated data has a higher
second-derivative witness for the original representative. -/
theorem C2GraphBoundaryAt_rough_poisson_patch_even (n : ℕ) (hn : 2 ≤ n)
    [Fact (1 ≤ ((2 * n : ℕ) : ℝ≥0∞))]
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E}
    (hx : PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
        MemLp f (2 * n : ℕ) (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P →
        ∃ wP : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U),
          SecondWitnessAtExponent (2 * n : ℕ) wP := by
  obtain ⟨δ, hδ, _, hpatch⟩ := physical_C2_rough_poisson_patch_even n hn
  obtain ⟨e, χ, hχ, hχc, hslope, _, _, hcenter, R, hR, hdom⟩ :=
    PlanarArxiv.BoundaryGeometry.finite_C2_small_slope_chart hx hδ
  obtain ⟨U, hU, hmem, hall⟩ :=
    hpatch e x hΩ hχ hχc hslope (c₀ := (0 : E)) hR hdom
  exact ⟨U, hU, hcenter ▸ hmem, hall⟩

end RadialPower.ProjectedLinear
