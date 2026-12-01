import LinearLocalizedRoughHigherPoisson
import LinearPhysicalHigherExponent
import LinearRigidRoughH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- A genuine small-slope physical chart produces a genuine higher-order
patch of the original solution. The physical patch is chosen before all
forcing and solution data; only their first-order higher integrability is used. -/
theorem physical_small_slope_poisson_patch_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (e : E ≃ₗᵢ[ℝ] E) (a : E) {Ω : Set E}, IsOpen Ω →
      ∀ {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ), HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
        ∀ {c₀ : E} {R : ℝ}, 0 < R →
          (∀ x ∈ ball c₀ R,orientedGraphChart e a (hχ.of_le (by norm_num)) x ∈ Ω ↔ x ∈ HP) →
          ∃ U : Set E, IsOpen U ∧ orientedGraphChart e a (hχ.of_le (by norm_num)) c₀ ∈ U ∧
            ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
              MemLp f (2*n : ℕ) (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
              ∀ w : DeGiorgi.MemW1pWitness 2 P Ω, WitnessAtExponent (2*n : ℕ) w →
                ∃ wP : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U),
                  SecondWitnessAtExponent (2*n : ℕ) wP := by
  obtain ⟨δ,hδ,hδ1,hcore⟩ := localized_small_slope_rough_poisson_even n hn
  refine ⟨δ,hδ,hδ1,?_⟩
  intro e a Ω hΩ χ hχ hc hχs c₀ R hR hdom
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  let S := (Rigid.chart e a) ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage (Rigid.chart e a).continuous
  let β : ContDiffBump c₀ := ⟨R/4,R/2,by positivity,by linarith⟩
  have hβs : tsupport β ⊆ ball c₀ R := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (show β.rOut < R by change R/2 < R; linarith)
  have hβ1 : EqOn (β : E → ℝ) (fun _ => 1) (ball c₀ (R/4)) := by
    intro x hx
    exact β.one_of_mem_closedBall (ball_subset_closedBall hx)
  refine ⟨T '' ball c₀ (R/4),T.isOpenMap _ isOpen_ball,
    ⟨c₀,mem_ball_self (by positivity : 0 < R/4),rfl⟩,?_⟩
  intro f P hf2 hfp hP w hw
  let wr := Rigid.pullbackWitness e a w
  have hwr : WitnessAtExponent (2*n : ℕ) wr := rigidPullbackWitness_atExponent e a w hw
  obtain ⟨wv,hv⟩ := hcore hS hχ hc hχs β.contDiff β.hasCompactSupport
    (fun x hx => hdom x (hβs hx))
    (hf2.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e a Ω))
    (hfp.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e a Ω))
    (Rigid.isH01Poisson_comp_chart e a hΩ hP) wr hwr
  apply graph_higher_returns_original_patch e a hΩ hχ hc
    (show R/4 ≤ R by linarith) hdom wv hv
  intro x hx
  change β x*(euclideanGraphLift χ ⁻¹' S).indicator
    ((P ∘ Rigid.chart e a) ∘ euclideanGraphLift χ) x = P (T x)
  have hxin : x ∈ euclideanGraphLift χ ⁻¹' S :=
    (hdom x (ball_subset_ball (by linarith : R/4 ≤ R) hx.1)).mpr hx.2
  rw [hβ1 hx.1,indicator_of_mem hxin,one_mul]
  rfl

end RadialPower.ProjectedLinear
