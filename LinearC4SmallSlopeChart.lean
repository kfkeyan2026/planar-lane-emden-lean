import LinearEuclideanTangentRotation
import LinearTangentGraphSide

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The original C4 boundary condition gives an actual arbitrarily small
global slope after an actual orthogonal rotation. The physical open side
is preserved near the original boundary point. -/
theorem C4GraphBoundaryAt_small_slope_side {Ω : Set E} {x : E}
    (hx : C4GraphBoundaryAt Ω x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : E ≃ₗᵢ[ℝ] E) (χ : ℝ → ℝ),
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧
      (∀ t, |deriv χ t| ≤ ε) ∧ χ 0 = 0 ∧ deriv χ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : E), Rigid.chart e x z ∈ Ω ↔ χ (z 0) < z 1 := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hb,he,hdom⟩ := hx
  obtain ⟨χ,hχ,hcomp,hbound,hχ0,hdχ0,hside⟩ :=
    tangent_C4_compact_small_slope_side (hψ.contDiffAt (hI.mem_nhds hc)) hε
  let b := euclideanGraphLift ψ (coordinatesToPlane (c,0))
  let m := deriv ψ c
  have hrot : Continuous (fun z : E => tangentRotation m z+b) :=
    (tangentRotation m).continuous.add continuous_const
  have hWnear : ∀ᶠ z in 𝓝 (0 : E), tangentRotation m z+b ∈ W := by
    have h0 : tangentRotation m (0 : E)+b=b := by simp
    exact hrot.continuousAt.tendsto.eventually (h0.symm ▸ hW.mem_nhds hb)
  have hpair : Continuous (fun z : E => (z 0,z 1)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have hsideE : ∀ᶠ z in 𝓝 (0 : E),
      ψ (c+tangentCos m*z 0-tangentSin m*z 1) <
        ψ c+tangentSin m*z 0+tangentCos m*z 1 ↔ χ (z 0)<z 1 :=
    (show Tendsto (fun z : E => (z 0,z 1)) (𝓝 (0:E)) (𝓝 ((0,0):ℝ×ℝ)) from
      hpair.continuousAt.tendsto).eventually hside
  refine ⟨(tangentRotation m).trans e,χ,hχ,hcomp,hbound,hχ0,hdχ0,?_⟩
  filter_upwards [hWnear,hsideE] with z hz hs
  have hcoord := tangentRotation_graph_coordinates ψ c z
  rw [← he,tangentRotation_chart_comp]
  have hd := hdom _ hz
  dsimp only [b,m] at hd
  rw [hcoord.1,hcoord.2] at hd
  exact hd.trans hs

/-- An actual compact small-slope boundary chart for the original domain.
The radius and chart depend only on the geometry and prescribed slope;
there are no assumptions on a PDE solution or its higher derivatives. -/
theorem C4GraphBoundaryAt_small_slope_chart {Ω : Set E} {x : E}
    (hx : C4GraphBoundaryAt Ω x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : E ≃ₗᵢ[ℝ] E) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ),
      HasCompactSupport χ ∧ (∀ t, |deriv χ t| ≤ ε) ∧
      χ 0 = 0 ∧ deriv χ 0 = 0 ∧
      orientedGraphChart e x (hχ.of_le (by norm_num)) 0=x ∧
      ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball (0 : E) R,
        orientedGraphChart e x (hχ.of_le (by norm_num)) z ∈ Ω ↔ z ∈ HP := by
  obtain ⟨e,χ,hχ,hcomp,hbound,hχ0,hdχ0,hside⟩ :=
    C4GraphBoundaryAt_small_slope_side hx hε
  have hzero : euclideanGraphLift χ (0 : E)=0 := by
    ext i
    fin_cases i
    · rfl
    · change 0+χ 0=0
      simp only [hχ0,add_zero]
  have hTzero : orientedGraphChart e x (hχ.of_le (by norm_num)) 0=x := by
    change Rigid.chart e x (euclideanGraphLift χ 0)=x
    rw [hzero,Rigid.chart_apply,map_zero,zero_add]
  have hcont : Continuous (euclideanGraphLift χ) :=
    (euclideanGraphLift_contDiff hχ).continuous
  have hnear : ∀ᶠ z in 𝓝 (0 : E),
      orientedGraphChart e x (hχ.of_le (by norm_num)) z∈Ω ↔ z∈HP := by
    have h := hcont.continuousAt.tendsto.eventually (hzero.symm ▸ hside)
    filter_upwards [h] with z hz
    change Rigid.chart e x (euclideanGraphLift χ z)∈Ω ↔ 0<z 1
    exact hz.trans (by change χ (z 0)<z 1+χ (z 0) ↔ 0<z 1; simp)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨e,χ,hχ,hcomp,hbound,hχ0,hdχ0,hTzero,R,hR,hball⟩

end RadialPower.ProjectedLinear
