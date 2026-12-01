import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball
import PaperC2HalfBallRepresentative

/-! Two-dimensional adapters for OpenAI math's finite-order halfspace extension.
The extension theorem is upstream OAI, commit 3344da59991ed94f9ba711217b29c1d760badfa6.
The original Sobolev representative is the separately checked Archon contribution.
This adapter constructs an ambient representative; it is not a new PDE estimate. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal ContDiff
namespace PlanarArxiv.OAIBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine C1 jet on the closed planar half-ball has an ambient C1 extension
after shrinking the radius. The boundary points are included in the equality. -/
theorem planar_halfball_C1_extension {r : ℝ} (hr : 0 < r) (v : E → ℝ)
    (hv : ContDiffOn ℝ 1 v (closedBall 0 r ∩ {x : E | 0 ≤ x 1})) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧
      EqOn g v (closedBall 0 (r/2) ∩ {x : E | 0 ≤ x 1}) := by
  have hlocal : ContDiffOn ℝ 1 v ({x : E | 0 ≤ x 1} ∩ ball 0 r) :=
    hv.mono (fun _ hx => ⟨ball_subset_closedBall hx.2,hx.1⟩)
  obtain ⟨g,hg,he⟩ :=
    OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_coordinate_halfball
      (N := 1) (1 : Fin 2) hr v hlocal
  exact ⟨g,hg,fun _ hx => he ⟨hx.2,hx.1⟩⟩

/-- The actual W2p weak jet, p>2, gives an ambient C1 function agreeing a.e.
with the original function. Its within derivative on the smaller closed half-ball
is exactly the continuous representative of the original weak gradient. -/
theorem actual_second_witness_ambient_C1 {u : E → ℝ} {p r : ℝ}
    (hp : 2 < p) (hr : 0 < r)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    (hw : SecondWitnessAtExponent (ENNReal.ofReal p) w) :
    ∃ (g : E → ℝ) (G : E → E), ContDiff ℝ 1 g ∧ Continuous G ∧
      (g =ᵐ[volume.restrict (ball 0 (r/2) ∩ UpperHalfPlane)] u) ∧
      (G =ᵐ[volume.restrict (ball 0 (r/2) ∩ UpperHalfPlane)] w.weakGrad) ∧
      ∀ x ∈ closedBall 0 (r/2) ∩ {x : E | 0 ≤ x 1},
        HasFDerivWithinAt g (innerSL ℝ (G x))
          (closedBall 0 (r/2) ∩ {x : E | 0 ≤ x 1}) x := by
  obtain ⟨v,G,_,hG,hvu,hGw,hv,hDv⟩ :=
    secondWitnessAtExponent_closedHalfBall_representative hp
      (show 0 ≤ (0 : E) 1 by simp) hr w hw
  obtain ⟨g,hg,he⟩ := planar_halfball_C1_extension hr v hv
  have hsub : ball (0 : E) (r/2) ∩ UpperHalfPlane ⊆ ball 0 r ∩ UpperHalfPlane :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hclosed : closedBall (0 : E) (r/2) ∩ {x : E | 0 ≤ x 1} ⊆
      closedBall 0 r ∩ {x : E | 0 ≤ x 1} :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith))
  have hae := ae_restrict_of_ae_restrict_of_subset hsub hvu
  have heae : g =ᵐ[volume.restrict (ball 0 (r/2) ∩ UpperHalfPlane)] v := by
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter upperHalfPlane_measurable)]
      with x hx
    exact he ⟨ball_subset_closedBall hx.1,(show 0 < x 1 from hx.2).le⟩
  refine ⟨g,G,hg,hG,heae.trans hae,
    ae_restrict_of_ae_restrict_of_subset hsub hGw,?_⟩
  intro x hx
  exact ((hDv x (hclosed hx)).mono hclosed).congr' he hx

/-- On the closed half-ball, the ambient derivative of the extension is the
same genuine weak gradient, by uniqueness of differentiation on the half-ball. -/
theorem actual_second_witness_ambient_gradient {u : E → ℝ} {p r : ℝ}
    (hp : 2 < p) (hr : 0 < r)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    (hw : SecondWitnessAtExponent (ENNReal.ofReal p) w) :
    ∃ (g : E → ℝ) (G : E → E), ContDiff ℝ 1 g ∧ Continuous G ∧
      (g =ᵐ[volume.restrict (ball 0 (r/2) ∩ UpperHalfPlane)] u) ∧
      (G =ᵐ[volume.restrict (ball 0 (r/2) ∩ UpperHalfPlane)] w.weakGrad) ∧
      ∀ x ∈ closedBall 0 (r/2) ∩ {x : E | 0 ≤ x 1},
        fderiv ℝ g x=innerSL ℝ (G x) := by
  obtain ⟨g,G,hg,hG,ha,hb,hd⟩ := actual_second_witness_ambient_C1 hp hr w hw
  refine ⟨g,G,hg,hG,ha,hb,?_⟩
  intro x hx
  have huniq := (ClassicalBridge.halfBall_geometry
    (show 0 ≤ (0 : E) 1 by simp) (half_pos hr)).2.2.2 x hx
  exact ((hg.differentiable one_ne_zero x).fderivWithin huniq).symm.trans
    ((hd x hx).fderivWithin huniq)

end PlanarArxiv.OAIBoundary
