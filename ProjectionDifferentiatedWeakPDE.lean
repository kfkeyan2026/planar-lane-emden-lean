import ProjectionMatrixWeakFlux
import ProjectionWeakDivergenceDerivative
import ProjectionWeakPDEIntegration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Differentiating a genuine weak divergence equation produces the actual
variational equation for the tangential derivative. The commutator is the
negative actual fderiv of the coefficient field, and density supplies all H01
tests. A true Sobolev witness for that commutator is required and instantiated
from compact finite-C3 graph data in the next module. -/
theorem differentiated_variational_equation {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin 2} {A : E → E →L[ℝ] E} (hA : ContDiff ℝ 1 A)
    {M D : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    (hD : ∀ x, ‖(fderiv ℝ A x) (EuclideanSpace.single i 1)‖ ≤ D)
    {u g : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wt : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (wg : DeGiorgi.MemW1pWitness 2 g Ω)
    (wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2
      (fun x => (-((fderiv ℝ A x) (EuclideanSpace.single i 1)) (w.weakGrad x)) j) Ω)
    (heq : ∀ φ, DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) = ∫ x in Ω, g x*φ x) :
    ∀ φ, DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (wt.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in Ω, ⟪-((fderiv ℝ A x) (EuclideanSpace.single i 1)) (w.weakGrad x),
          wφ.weakGrad x⟫_ℝ)+∫ x in Ω, wg.weakGrad x i*φ x := by
  have hGH (j : Fin 2) : DeGiorgi.HasWeakPartialDeriv i
      (fun x => wt.weakGrad x j) (fun x => w.weakGrad x j) Ω :=
    weak_mixed_partial_commute (w.isWeakGrad j) (w.isWeakGrad i) (wt.isWeakGrad j)
  have hm := matrix_weak_product_rule_L2 hΩ hA w.weakGrad_component_memLp
    wt.weakGrad_component_memLp hGH hM hD
  let dflux : E → E := fun x => A x (wt.weakGrad x)+
    ((fderiv ℝ A x) (EuclideanSpace.single i 1)) (w.weakGrad x)
  have hOrig : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∑ j : Fin 2, ∫ x in Ω,
        (A x (w.weakGrad x)) j*(fderiv ℝ φ x) (EuclideanSpace.single j 1)) =
          ∫ x in Ω, g x*φ x := by
    intro φ hφ hc hs
    rw [← integral_inner_smoothGrad_eq_sum (fun j => (hm j).2.1) hφ hc]
    exact heq φ (DeGiorgi.smoothTest_memH01 hΩ ⟨hφ,hc,hs⟩)
      (DeGiorgi.smoothTestWitness hΩ ⟨hφ,hc,hs⟩)
  have hDE := projection_weak_divergence_derivative (fun j => (hm j).2.1)
    (fun j => (hm j).2.2) wg.memLp (wg.weakGrad_component_memLp i)
    (fun j => (hm j).1) (wg.isWeakGrad i) hOrig
  apply sobolev_forcing_extends_to_H01 hΩ hA.continuous (fun x _ => hM x)
    wt wF (wg.weakGrad_component_memLp i)
  intro φ hφ
  let wφ := DeGiorgi.smoothTestWitness hΩ hφ
  have hdiff : (∫ x in Ω, ⟪dflux x,wφ.weakGrad x⟫_ℝ) =
      ∫ x in Ω, wg.weakGrad x i*φ x := by
    change (∫ x in Ω, ⟪dflux x,DeGiorgi.smoothGradField φ x⟫_ℝ) = _
    exact (integral_inner_smoothGrad_eq_sum (F := dflux) (fun j => (hm j).2.2)
      hφ.1 hφ.2.1).trans (hDE φ hφ.1 hφ.2.1 hφ.2.2)
  have hAG := bounded_continuous_clm_memLp hΩ hA.continuous (fun x _ => hM x) wt.weakGrad_memLp
  have hF : MemLp (fun x => -((fderiv ℝ A x) (EuclideanSpace.single i 1)) (w.weakGrad x))
      2 (volume.restrict Ω) := MemLp.of_eval_piLp (fun j => (wF j).memLp)
  have he (x : E) : ⟪dflux x,wφ.weakGrad x⟫_ℝ =
      ⟪A x (wt.weakGrad x),wφ.weakGrad x⟫_ℝ-
        ⟪-((fderiv ℝ A x) (EuclideanSpace.single i 1)) (w.weakGrad x),wφ.weakGrad x⟫_ℝ := by
    simp [dflux,inner_add_left,sub_eq_add_neg]
  simp_rw [he] at hdiff
  rw [integral_sub (inner_L2_integrable hAG wφ.weakGrad_memLp)
    (inner_L2_integrable hF wφ.weakGrad_memLp)] at hdiff
  change (∫ x in Ω, ⟪A x (wt.weakGrad x),wφ.weakGrad x⟫_ℝ) =
    (∫ x in Ω, ⟪-((fderiv ℝ A x) (EuclideanSpace.single i 1)) (w.weakGrad x),
      wφ.weakGrad x⟫_ℝ)+∫ x in Ω, wg.weakGrad x i*φ x
  linarith only [hdiff]

end RadialPower.ProjectionBoundaryRegularity
