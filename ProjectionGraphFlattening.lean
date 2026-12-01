import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set
open scoped ContDiff

namespace RadialPower.ProjectionBoundaryGeometry

/-- Cartesian coordinates on the plane; no smoothness outside the chart interval is needed. -/
abbrev Coordinates := ℝ × ℝ

def graphLift (ψ : ℝ → ℝ) (z : Coordinates) : Coordinates :=
  (z.1, z.2 + ψ z.1)

def graphFlatten (ψ : ℝ → ℝ) (z : Coordinates) : Coordinates :=
  (z.1, z.2 - ψ z.1)

def graphSlab (I : Set ℝ) : Set Coordinates := {z | z.1 ∈ I}

theorem graphFlatten_graphLift (ψ : ℝ → ℝ) (z : Coordinates) :
    graphFlatten ψ (graphLift ψ z) = z := by
  simp [graphFlatten, graphLift]

theorem graphLift_graphFlatten (ψ : ℝ → ℝ) (z : Coordinates) :
    graphLift ψ (graphFlatten ψ z) = z := by
  simp [graphFlatten, graphLift]

theorem graphLift_contDiffOn {ψ : ℝ → ℝ} {I : Set ℝ} {n : ℕ∞ω}
    (hψ : ContDiffOn ℝ n ψ I) : ContDiffOn ℝ n (graphLift ψ) (graphSlab I) := by
  exact contDiffOn_fst.prodMk (contDiffOn_snd.add
    (hψ.comp contDiffOn_fst (fun _ hz => hz)))

theorem graphFlatten_contDiffOn {ψ : ℝ → ℝ} {I : Set ℝ} {n : ℕ∞ω}
    (hψ : ContDiffOn ℝ n ψ I) : ContDiffOn ℝ n (graphFlatten ψ) (graphSlab I) := by
  exact contDiffOn_fst.prodMk (contDiffOn_snd.sub
    (hψ.comp contDiffOn_fst (fun _ hz => hz)))

/-- The actual finite-smooth graph chart, with an explicit inverse on the same open slab. -/
def graphChart {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hψ : ContinuousOn ψ I) : OpenPartialHomeomorph Coordinates Coordinates where
  toFun := graphLift ψ
  invFun := graphFlatten ψ
  source := graphSlab I
  target := graphSlab I
  map_source' := fun _ hz => hz
  map_target' := fun _ hz => hz
  left_inv' := fun z _ => graphFlatten_graphLift ψ z
  right_inv' := fun z _ => graphLift_graphFlatten ψ z
  open_source := hI.preimage continuous_fst
  open_target := hI.preimage continuous_fst
  continuousOn_toFun := continuousOn_fst.prodMk (continuousOn_snd.add
    (hψ.comp continuousOn_fst (fun _ hz => hz)))
  continuousOn_invFun := continuousOn_fst.prodMk (continuousOn_snd.sub
    (hψ.comp continuousOn_fst (fun _ hz => hz)))

theorem graphChart_finite_smooth {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hψ : ContDiffOn ℝ 4 ψ I) :
    ContDiffOn ℝ 4 (graphChart hI hψ.continuousOn) (graphSlab I) ∧
    ContDiffOn ℝ 4 (graphChart hI hψ.continuousOn).symm (graphSlab I) :=
  ⟨graphLift_contDiffOn hψ, graphFlatten_contDiffOn hψ⟩

theorem graphChart_contDiffAt {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hψ : ContDiffOn ℝ 4 ψ I) {z : Coordinates} (hz : z.1 ∈ I) :
    ContDiffAt ℝ 4 (graphChart hI hψ.continuousOn) z ∧
    ContDiffAt ℝ 4 (graphChart hI hψ.continuousOn).symm z := by
  have hs : IsOpen (graphSlab I) := hI.preimage continuous_fst
  exact ⟨(graphLift_contDiffOn hψ z hz).contDiffAt (hs.mem_nhds hz),
    (graphFlatten_contDiffOn hψ z hz).contDiffAt (hs.mem_nhds hz)⟩

/-- The graph itself and both sides correspond exactly, not just up to a germ. -/
theorem graphFlatten_boundary_and_sides (ψ : ℝ → ℝ) (z : Coordinates) :
    ((graphFlatten ψ z).2 = 0 ↔ z.2 = ψ z.1) ∧
    (0 < (graphFlatten ψ z).2 ↔ ψ z.1 < z.2) ∧
    (0 ≤ (graphFlatten ψ z).2 ↔ ψ z.1 ≤ z.2) := by
  simp [graphFlatten, sub_eq_zero, sub_pos, sub_nonneg]

def liftDerivative (a : ℝ) : Coordinates →L[ℝ] Coordinates :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + a • ContinuousLinearMap.fst ℝ ℝ ℝ)

def flattenDerivative (a : ℝ) : Coordinates →L[ℝ] Coordinates :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem graphLift_hasFDerivAt {ψ : ℝ → ℝ} {x a : ℝ}
    (hψ : HasDerivAt ψ a x) (y : ℝ) :
    HasFDerivAt (graphLift ψ) (liftDerivative a) (x,y) := by
  have hcomp : HasFDerivAt (fun z : Coordinates => ψ z.1)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ) (x,y) := by
    convert! hψ.hasFDerivAt.comp (x,y) (hasFDerivAt_fst : HasFDerivAt (Prod.fst : Coordinates → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x,y)) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [mul_comm]
  exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hcomp)

theorem graphFlatten_hasFDerivAt {ψ : ℝ → ℝ} {x a : ℝ}
    (hψ : HasDerivAt ψ a x) (y : ℝ) :
    HasFDerivAt (graphFlatten ψ) (flattenDerivative a) (x,y) := by
  have hcomp : HasFDerivAt (fun z : Coordinates => ψ z.1)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ) (x,y) := by
    convert! hψ.hasFDerivAt.comp (x,y) (hasFDerivAt_fst : HasFDerivAt (Prod.fst : Coordinates → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x,y)) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [mul_comm]
  exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hcomp)

theorem graphChart_actual_fderiv {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {z : Coordinates} (hz : z.1 ∈ I) :
    fderiv ℝ (graphLift ψ) z = liftDerivative (deriv ψ z.1) ∧
    fderiv ℝ (graphFlatten ψ) z = flattenDerivative (deriv ψ z.1) := by
  have hd := ((hψ z.1 hz).contDiffAt (hI.mem_nhds hz)).differentiableAt
    (by norm_num : (4 : ℕ∞ω) ≠ 0)
  exact ⟨(graphLift_hasFDerivAt hd.hasDerivAt z.2).fderiv,
    (graphFlatten_hasFDerivAt hd.hasDerivAt z.2).fderiv⟩

theorem graph_derivatives_inverse (a : ℝ) :
    (flattenDerivative a).comp (liftDerivative a) = ContinuousLinearMap.id ℝ Coordinates ∧
    (liftDerivative a).comp (flattenDerivative a) = ContinuousLinearMap.id ℝ Coordinates := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro z <;> simp [flattenDerivative, liftDerivative]

end RadialPower.ProjectionBoundaryGeometry


