import LinearSecondDerivativeLpOperators
import LinearHigherCoverNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Operator bounds control every genuine weak-derivative representative
of the same function. No norm of an infinite extended integral is used. -/
theorem secondWeakLpSize_le_derivative_operators
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : X →L[ℝ] Lp ℝ p (volume.restrict Ω))
    (D : Fin 2 → X →L[ℝ] Lp ℝ p (volume.restrict Ω))
    (H : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ p (volume.restrict Ω))
    (hD : ∀ x i, DeGiorgi.HasWeakPartialDeriv i (D i x) (S x) Ω)
    (hH : ∀ x i j, DeGiorgi.HasWeakPartialDeriv j (H i j x) (D i x) Ω)
    (x : X) {u : E → ℝ} (hS : (S x : E → ℝ) =ᵐ[volume.restrict Ω] u)
    (w : DeGiorgi.MemW1pWitness p u Ω)
    (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness p (fun y => w.weakGrad y i) Ω) :
    secondWeakLpSize w wd ≤
      (‖S‖+(∑ i,‖D i‖)+(∑ i, (‖D i‖+∑ j,‖H i j‖)))*‖x‖ := by
  have hp : 1 ≤ p := Fact.out
  have hd (i : Fin 2) : (D i x : E → ℝ) =ᵐ[volume.restrict Ω] (fun y => w.weakGrad y i) :=
    (weakPartial_congr_ae (hD x i) hS (Filter.EventuallyEq.rfl)).ae_eq hΩ
      (w.isWeakGrad i) ((Lp.memLp (D i x)).locallyIntegrable hp)
      ((w.weakGrad_component_memLp i).locallyIntegrable hp)
  have hh (i j : Fin 2) :
      (H i j x : E → ℝ) =ᵐ[volume.restrict Ω] (fun y => (wd i).weakGrad y j) :=
    (weakPartial_congr_ae (hH x i j) (hd i) (Filter.EventuallyEq.rfl)).ae_eq hΩ
      ((wd i).isWeakGrad j) ((Lp.memLp (H i j x)).locallyIntegrable hp)
      (((wd i).weakGrad_component_memLp j).locallyIntegrable hp)
  have huN : (eLpNorm u p (volume.restrict Ω)).toReal = ‖S x‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae hS]
  have hdN (i : Fin 2) :
      (eLpNorm (fun y => w.weakGrad y i) p (volume.restrict Ω)).toReal = ‖D i x‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hd i)]
  have hhN (i j : Fin 2) :
      (eLpNorm (fun y => (wd i).weakGrad y j) p (volume.restrict Ω)).toReal = ‖H i j x‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hh i j)]
  simp only [secondWeakLpSize,firstWeakLpSize,huN,hdN,hhN]
  have hsumD := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => (D i).le_opNorm x)
  have hsumH := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
    add_le_add ((D i).le_opNorm x)
      (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => (H i j).le_opNorm x)))
  have hle := add_le_add (add_le_add (S.le_opNorm x) hsumD) hsumH
  simpa only [add_mul,Finset.sum_mul,Finset.sum_add_distrib] using hle

end RadialPower.ProjectedLinear
