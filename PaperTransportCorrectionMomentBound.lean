import TransportCorrectionMomentBound
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperTransportOriginalDataClauses
import NonlinearClosedData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching PlanarArxiv.Construction.TransportData ProjectedLinear Residual LinearInverse NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def actualTestingTransportDerivative {n : ℕ} (χ ζ : ℝ → ℝ) (p κ : ℝ)
    (z : (Fin n → E) → Fin n → ℝ×ℝ) (ξ v : Fin n → E) (i : Fin n×Fin 2) : E → ℝ :=
  fun x => deriv (fun t : ℝ => translationTestingWeight χ
    (Real.exp (-physicalMatchingL p κ z i.1 (ξ+t • v))) ((ξ+t • v) i.1) i.2
    (x+t • configurationTransportVelocity ζ ξ v x)) 0

/-- The right-hand sides of the differentiated orthogonality constraints.
They are retained as genuine integrals of the actual transported multiplier. -/
def retainedTestingMoment {n : ℕ} {Ω : Set E} (χ ζ : ℝ → ℝ) (p κ : ℝ)
    (z : (Fin n → E) → Fin n → ℝ×ℝ) (ξ v : Fin n → E)
    (a : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (i : Fin n×Fin 2) : ℝ :=
  -(∫x in Ω,actualTestingTransportDerivative χ ζ p κ z ξ v i x *
    (closedDatumExtension a.1 x+closedDatumExtension a.2 x))

/-- Lemma 4.2 supplies the true multiplier derivative and its integral bound.
The correction enters only through its existing supremum norm. -/
theorem actual_retained_testing_moments_bound {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (z : (Fin n → E) → Fin n → ℝ×ℝ)
    (RU RV : (Fin n → E) → Fin n → E → ℝ)
    (ζ : ℝ → ℝ) (ξ v : Fin n → E) {χ : ℝ → ℝ} {m σ η C : ℝ}
    (hdata : Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η C)
    (a : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    (∀i : Fin n×Fin 2,IntegrableOn (fun x =>
      actualTestingTransportDerivative χ ζ p κ z ξ v i x *
        (closedDatumExtension a.1 x+closedDatumExtension a.2 x)) Ω) ∧
    (∑i : Fin n×Fin 2,|retainedTestingMoment χ ζ p κ z ξ v a i|) ≤
      (Fintype.card (Fin n×Fin 2):ℝ)*(2*C*‖a‖) := by
  classical
  let F : E → ℝ := fun x => closedDatumExtension a.1 x+closedDatumExtension a.2 x
  have hF : Continuous F := (closedDatumExtension a.1).continuous.add (closedDatumExtension a.2).continuous
  have hFb (x : E) : ‖F x‖ ≤ 2*‖a‖ := by
    have h1 := (closedDatumExtension a.1).norm_coe_le_norm x
    have h2 := (closedDatumExtension a.2).norm_coe_le_norm x
    rw [closedDatumExtension_norm] at h1 h2
    have htri := norm_add_le (closedDatumExtension a.1 x) (closedDatumExtension a.2 x)
    dsimp only [F]
    linarith [norm_fst_le a,norm_snd_le a]
  have hi (i : Fin n×Fin 2) :
      IntegrableOn (fun x => actualTestingTransportDerivative χ ζ p κ z ξ v i x*F x) Ω ∧
      |retainedTestingMoment χ ζ p κ z ξ v a i| ≤ 2*C*‖a‖ := by
    obtain ⟨D,hDc,hDi,hD,hDb⟩ := hdata.testing i.1 i.2
    have heq : actualTestingTransportDerivative χ ζ p κ z ξ v i=D := by
      funext x
      exact (hD x).deriv
    have hw (x : E) : 1 ≤ residualWeight σ
        (fun j => Real.exp (-physicalMatchingL p κ z j ξ)) ξ x :=
      (residualWeight_bounds σ _ ξ (fun _ => Real.exp_pos _) x).1
    have hs := (continuous_datum_starGauge hb hDc.continuousOn
      (fun x _ => hw x)).2.1
    have hI : (∫x in Ω,|D x|) ≤ C := by linarith [hDb]
    have hprod : IntegrableOn (fun x => D x*F x) Ω :=
      hDi.integrableOn.mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
    refine ⟨by simpa only [heq] using hprod,?_⟩
    have hbound : ‖∫x in Ω,D x*F x‖ ≤ ∫x in Ω,|D x| * (2*‖a‖) := by
      apply norm_integral_le_of_norm_le (hDi.integrableOn.norm.mul_const (2*‖a‖))
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul,Real.norm_eq_abs (D x)]
        exact mul_le_mul_of_nonneg_left (hFb x) (abs_nonneg _)
    rw [integral_mul_const] at hbound
    have hh := hbound.trans (mul_le_mul_of_nonneg_right hI (by positivity))
    simpa only [retainedTestingMoment,heq,F,abs_neg,Real.norm_eq_abs,
      mul_assoc,mul_left_comm,mul_comm] using hh
  refine ⟨fun i => (hi i).1,?_⟩
  calc
    _ ≤ ∑_i : Fin n×Fin 2,2*C*‖a‖ := Finset.sum_le_sum (fun i _ => (hi i).2)
    _ = _ := by simp

end PlanarArxiv.Construction
