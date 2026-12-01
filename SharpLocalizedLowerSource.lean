import SharpHalfBallGradientHolder
import LinearGraphCutoffHigherSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal InnerProductSpace ContDiff Topology

namespace RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

def graphCutoffCoefficient (χ : ℝ → ℝ) (η : E → ℝ) (i : Fin 2) (x : E) : ℝ :=
  (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) i

/-- This expression contains only the value and first derivative of the
original solution. All second derivatives act on the fixed cutoff or chart. -/
def graphLowerJet (χ : ℝ → ℝ) (η : E → ℝ)
    (x : E) (a : ℝ) (L : E →L[ℝ] ℝ) : ℝ :=
  -2 * (∑ i : Fin 2, graphCutoffCoefficient χ η i x * L (EuclideanSpace.single i 1)) -
    a * (∑ i : Fin 2, fderiv ℝ (graphCutoffCoefficient χ η i) x (EuclideanSpace.single i 1)) -
    deriv (deriv χ) (x 0) *
      (η x * L (EuclideanSpace.single 1 1) + a * fderiv ℝ η x (EuclideanSpace.single 1 1))

def graphLowerSource (χ : ℝ → ℝ) (η f u : E → ℝ) (S : Set E) (x : E) : ℝ :=
  η x * f x + graphLowerJet χ η x (u x) (fderivWithin ℝ u S x)

/-- Local classical identification is valid for any original ambient weak
witness, after restriction to the open half-ball. -/
theorem local_halfBall_classical_gradient_ae {c : E} (hc : 0 ≤ c 1)
    {r : ℝ} (hr : 0 < r) {Ω : Set E} {f u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall c r ∩ {x : E | 0 ≤ x 1}))
    (w : DeGiorgi.MemW1pWitness 2 f Ω)
    (hs : ball c r ∩ HP ⊆ Ω)
    (he : f =ᵐ[volume.restrict (ball c r ∩ HP)] u) (i : Fin 2) :
    (fun x => fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x
      (EuclideanSpace.single i 1)) =ᵐ[volume.restrict (ball c r ∩ HP)]
      fun x => w.weakGrad x i := by
  obtain ⟨ho, _, hcl, hud⟩ := halfBall_geometry hc hr
  have hsub : ball c r ∩ HP ⊆ closedBall c r ∩ {x : E | 0 ≤ x 1} :=
    fun x hx => ⟨ball_subset_closedBall hx.1, (show 0 < x 1 from hx.2).le⟩
  let wr := w.restrict ho hs
  let wu := witnessOfAE wr he
  have hu' : ContDiffOn ℝ 1 u (closure (ball c r ∩ HP)) := by
    simpa only [hcl] using hu
  have hud' : UniqueDiffOn ℝ (closure (ball c r ∩ HP)) := by
    simpa only [hcl] using hud
  let wc := SignedGreen.closedClassicalWitness ho
    (isBounded_ball.subset inter_subset_left) hud' hu'
  have hg := DeGiorgi.MemW1pWitness.ae_eq ho wu wc
  filter_upwards [hg, ae_restrict_mem ho.measurableSet] with x hx hxm
  rw [fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hxm) hsub)]
  change w.weakGrad x = DeGiorgi.smoothGradField u x at hx
  rw [hx]
  rfl

theorem graph_cutoff_inner_eq (χ : ℝ → ℝ) (η : E → ℝ) (x G : E) :
    ⟪graphCoefficientField χ x G, DeGiorgi.smoothGradField η x⟫_ℝ =
      ∑ i : Fin 2, graphCutoffCoefficient χ η i x * G i := by
  rw [coefficientPlane_inner]
  obtain ⟨h0,h1⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) G
  obtain ⟨g0,g1⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (DeGiorgi.smoothGradField η x)
  simp only [graphCutoffCoefficient, graphCoefficientField, h0,h1,g0,g1,Fin.sum_univ_two]
  ring

/-- The actual scalar source after cutoff-flux reduction and conversion to
nondivergence form agrees with an explicit lower-order classical expression.
The weak witnesses are arbitrary representatives of the original functions. -/
theorem graph_localized_lower_source_ae {c : E} (hc : 0 ≤ c 1)
    {r : ℝ} (hr : 0 < r) {Ω : Set E}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {η f u : E → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hu : ContDiffOn ℝ 1 u (closedBall c r ∩ {x : E | 0 ≤ x 1}))
    (hs : ball c r ∩ HP ⊆ Ω)
    (wu : DeGiorgi.MemW1pWitness 2 u Ω)
    (wv : DeGiorgi.MemW1pWitness 2 (fun x => η x * Ω.indicator u x) HP)
    (wF : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
      (fun x => cutoffFlux Ω (graphCoefficientField χ) u η x i) univ) :
    (fun x => cutoffForcing Ω (graphCoefficientField χ) wu.weakGrad f η x -
      (∑ i : Fin 2, (wF i).weakGrad x i) - deriv (deriv χ) (x 0) * wv.weakGrad x 1)
      =ᵐ[volume.restrict (ball c r ∩ HP)]
        graphLowerSource χ η f u (closedBall c r ∩ {x : E | 0 ≤ x 1}) := by
  let S := closedBall c r ∩ {x : E | 0 ≤ x 1}
  let T := ball c r ∩ HP
  have ho : IsOpen T := (halfBall_geometry hc hr).1
  have ht : T ⊆ S := fun x hx =>
    ⟨ball_subset_closedBall hx.1, (show 0 < x 1 from hx.2).le⟩
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hcoef (i : Fin 2) : ContDiff ℝ 1 (graphCutoffCoefficient χ η i) :=
    (graph_cutoff_coefficient_C1_compact hχ hη hηc i).1
  have hwu (i : Fin 2) := local_halfBall_classical_gradient_ae hc hr hu wu hs
    (Eventually.of_forall (fun _ => rfl)) i
  have hv : (fun x => η x * Ω.indicator u x) =ᵐ[volume.restrict T]
      (fun x => η x * u x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [indicator_of_mem (hs hx)]
  have hwv := local_halfBall_classical_gradient_ae hc hr
    (hη1.contDiffOn.mul hu) wv inter_subset_right hv 1
  have hf (i : Fin 2) :
      (fun x => cutoffFlux Ω (graphCoefficientField χ) u η x i) =ᵐ[volume.restrict T]
        (fun x => graphCutoffCoefficient χ η i x * u x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    simp only [cutoffFlux,indicator_of_mem (hs hx),PiLp.smul_apply,smul_eq_mul,
      graphCutoffCoefficient]
    ring
  have hwF (i : Fin 2) := local_halfBall_classical_gradient_ae hc hr
    ((hcoef i).contDiffOn.mul hu) (wF i) (subset_univ _) (hf i) i
  filter_upwards [hwu 0,hwu 1,hwv,hwF 0,hwF 1,ae_restrict_mem ho.measurableSet]
    with x hu0 hu1 hv1 hF0 hF1 hx
  have hSn : S ∈ 𝓝 x := mem_of_superset (ho.mem_nhds hx) ht
  have huD : DifferentiableAt ℝ u x :=
    ((hu x (ht hx)).differentiableWithinAt (by norm_num)).differentiableAt hSn
  have hηD := hη1.differentiable (by norm_num) x
  have hcD (i : Fin 2) := (hcoef i).differentiable (by norm_num) x
  rw [fderivWithin_of_mem_nhds hSn] at hu0 hu1 hv1 hF0 hF1
  rw [fderiv_fun_mul hηD huD] at hv1
  rw [fderiv_fun_mul (hcD 0) huD] at hF0
  rw [fderiv_fun_mul (hcD 1) huD] at hF1
  simp only [add_apply,smul_apply,smul_eq_mul] at hv1 hF0 hF1
  simp only [cutoffForcing,indicator_of_mem (hs hx),graph_cutoff_inner_eq,
    Fin.sum_univ_two,graphLowerSource,graphLowerJet]
  rw [fderivWithin_of_mem_nhds hSn,←hu0,←hu1,←hv1,←hF0,←hF1]
  ring

end RadialPower.SharpSchauder
