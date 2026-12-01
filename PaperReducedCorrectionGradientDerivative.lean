import ReducedCorrectionGradientDerivative
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCorrectionGradientOperator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary parameter derivative of the whole closed gradient field
is the actual spatial gradient of the same BCF solution derivative. -/
theorem actual_dirichlet_gradient_hasDerivAt {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ))
    (hG : ∀f,IsH01Poisson Ω (closedDatumExtension f) (closedDatumExtension (G f)))
    (F W : ℝ → closure Ω →ᵇ ℝ) (DF DW : closure Ω →ᵇ ℝ) (t₀ : ℝ)
    (hF : HasDerivAt F DF t₀) (hW : HasDerivAt W DW t₀)
    (he : ∀ᶠt in 𝓝 t₀,W t=G (F t)) :
    ∃V : ℝ → closure Ω →ᵇ (Plane →L[ℝ] ℝ),
    ∃DV : closure Ω →ᵇ (Plane →L[ℝ] ℝ),
      HasDerivAt V DV t₀ ∧
      (∀ᶠt in 𝓝 t₀,∀x:closure Ω,V t x=fderivWithin ℝ (closedDatumExtension (W t)) (closure Ω) x) ∧
      (∀x:closure Ω,DV x=fderivWithin ℝ (closedDatumExtension DW) (closure Ω) x) := by
  obtain ⟨J,hJ⟩ := exists_closed_dirichlet_gradient_operator hΩ hb hgraph G hG
  have hDW : DW=G DF := hW.unique
    ((G.hasFDerivAt.comp_hasDerivAt t₀ hF).congr_of_eventuallyEq he)
  have hJd := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := closure Ω →ᵇ ℝ)
    (F := closure Ω →ᵇ (Plane →L[ℝ] ℝ)) (x := F t₀) J
  have hJD : HasDerivAt (fun t => J (F t)) (J DF) t₀ := by
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
      (F := closure Ω →ᵇ ℝ) (E := closure Ω →ᵇ (Plane →L[ℝ] ℝ)) t₀ hJd hF
  refine ⟨fun t => J (F t),J DF,hJD,?_,?_⟩
  · filter_upwards [he] with t ht
    intro x
    rw [ht]
    exact hJ (F t) x
  · intro x
    rw [hDW]
    exact hJ DF x

end PlanarArxiv.Construction
