import ConstructedNondegenerateMomentOperator
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import ConstructedNondegenerateMatrix
import PaperConstructedNondegenerateMomentUniform

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open scoped BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate RadialPower.TransportCorrection RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction

def finiteMatrixOperator {ι:Type*} [Fintype ι] (M:ι→ι→ℝ) : (ι→ℝ)→L[ℝ](ι→ℝ) :=
  ContinuousLinearMap.pi (fun i=>∑j,M i j • (ContinuousLinearMap.proj j : (ι→ℝ)→L[ℝ]ℝ))

theorem finiteMatrixOperator_apply {ι:Type*} [Fintype ι] (M:ι→ι→ℝ) (x:ι→ℝ) (i:ι) :
    finiteMatrixOperator M x i=∑j,M i j*x j := by
  simp only [finiteMatrixOperator,ContinuousLinearMap.pi_apply,sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]

theorem exists_row_scaled_matrix_equiv {ι:Type*} [Fintype ι] [DecidableEq ι]
    (M:ι→ι→ℝ) (w:ι→ℝ) (hw:∀i,w i≠0) {g e:ℝ}
    (he:0≤e) (hgap:(Fintype.card ι:ℝ)*e < |g|)
    (hM:∀i j,|w i*M i j-(if i=j then g else 0)|≤e) :
    ∃E:(ι→ℝ)≃L[ℝ](ι→ℝ),∀x i,E x i=∑j,M i j*x j := by
  have hb:=row_scaled_matrix_bijective_of_near_scalar M w hw he hgap hM
  have heq:(finiteMatrixOperator M : (ι→ℝ)→(ι→ℝ))=(fun x i=>∑j,M i j*x j):=by
    funext x i
    exact finiteMatrixOperator_apply M x i
  have hbij:Function.Bijective (finiteMatrixOperator M):=by rw [heq]; exact hb
  refine ⟨ContinuousLinearEquiv.ofBijective (finiteMatrixOperator M)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2),?_⟩
  intro x i
  exact finiteMatrixOperator_apply M x i

end PlanarArxiv.Construction
