import PaperPerronSymmetry
import ReducedSymmetricDiagonalDerivative

/-! Joint regularity and the true diagonal derivative of the Perron Robin
function on the original C2 domain. The first variable is the observation
point, consistently with Perron.green and the manuscript convention G=Gamma-H. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology ContDiff

namespace PlanarArxiv.Perron
local notation "P" => EuclideanSpace ℝ (Fin 2)
private abbrev J := complexPlaneIsometry.symm

/-- Actual regular part in observation/source order. -/
def regularValue (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) (x ξ : P) : ℝ :=
  PDELibNextR25.PlanarGreenRobin.regularPart (domain D hg) (J ξ) (J x)

theorem green_eq_fundamental_sub_regularValue (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) (x ξ : P) :
    green D hg x ξ = -Real.log ‖x-ξ‖/(2*Real.pi)-regularValue D hg x ξ := by
  change -Real.log ‖J x-J ξ‖/(2*Real.pi)-regularValue D hg x ξ = _
  rw [← J.map_sub,J.norm_map]

theorem regularValue_symmetric (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x y : P} (hx : x ∈ D.region) (hy : y ∈ D.region) :
    regularValue D hg x y=regularValue D hg y x := by
  have he := green_symmetric D hg hx hy
  rw [green_eq_fundamental_sub_regularValue,green_eq_fundamental_sub_regularValue,
    norm_sub_rev y x] at he
  linarith

theorem robinValue_eq_regularValue_diagonal (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) (x : P) :
    robinValue D hg x=regularValue D hg x x := rfl

/-- Joint C2 at and across the diagonal comes from the actual R25 Perron
regularLift family, transported by the real-linear complex-plane isometry. -/
theorem regularValue_joint_C2 (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ContDiffOn ℝ 2 (fun z : P × P => regularValue D hg z.1 z.2)
      (D.region ×ˢ D.region) := by
  let A := domain D hg
  have hJ : ContDiff ℝ 2 (fun z : P × P => (J z.2,J z.1)) :=
    (J.toContinuousLinearEquiv.contDiff.comp contDiff_snd).prodMk
      (J.toContinuousLinearEquiv.contDiff.comp contDiff_fst)
  have hreg := ((PDELibNextR25.HarmonicDiagonalC2.regularLift_joint_contDiffOn_two A).neg.div_const
    (8*Real.pi)).comp hJ.contDiffOn (show MapsTo (fun z : P × P => (J z.2,J z.1))
      (D.region ×ˢ D.region) (A.region ×ˢ A.region) from by
        intro z hz
        constructor
        · change complexPlaneIsometry (complexPlaneIsometry.symm z.2) ∈ D.region
          simpa only [complexPlaneIsometry.apply_symm_apply] using hz.2
        · change complexPlaneIsometry (complexPlaneIsometry.symm z.1) ∈ D.region
          simpa only [complexPlaneIsometry.apply_symm_apply] using hz.1)
  exact hreg

theorem robinValue_C2 (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ContDiffOn ℝ 2 (robinValue D hg) D.region := by
  change ContDiffOn ℝ 2 (fun x : P => regularValue D hg x x) D.region
  exact (regularValue_joint_C2 D hg).comp (f := fun x : P => (x,x))
    (contDiffOn_id.prodMk contDiffOn_id) (fun _ hx => ⟨hx,hx⟩)

/-- The moving diagonal differentiates both true variables; symmetry gives
the factor two multiplying the observation derivative of the regular part. -/
theorem robinValue_fderiv_eq_twice_regularValue (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x : P} (hx : x ∈ D.region) :
    fderiv ℝ (robinValue D hg) x =
      (2 : ℝ) • fderiv ℝ (fun y => regularValue D hg y x) x := by
  exact RadialPower.ReducedEquations.reduced_symmetric_diagonal_derivative D.isOpen
    ((regularValue_joint_C2 D hg).of_le (by norm_num))
    (fun y hy z hz => regularValue_symmetric D hg hy hz) hx

theorem robinValue_gradient_eq_twice_regularValue (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x : P} (hx : x ∈ D.region) :
    DeGiorgi.smoothGradField (robinValue D hg) x =
      (2 : ℝ) • DeGiorgi.smoothGradField (fun y => regularValue D hg y x) x := by
  ext i
  have he := congrArg (fun L : P →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
    (robinValue_fderiv_eq_twice_regularValue D hg hx)
  simpa only [DeGiorgi.smoothGradField,PiLp.toLp_apply,PiLp.smul_apply,
    smul_apply,smul_eq_mul] using he

end PlanarArxiv.Perron
