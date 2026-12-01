import SignedGreenBoundedDirichletC1
import SignedGreenPoissonAddition
import Mathlib.Topology.TietzeExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def closedDatumExtension {Ω : Set E} (f : closure Ω →ᵇ ℝ) : E →ᵇ ℝ :=
  (f.exists_norm_eq_domRestrict_eq_of_closed isClosed_closure).choose

theorem closedDatumExtension_norm {Ω : Set E} (f : closure Ω →ᵇ ℝ) :
    ‖closedDatumExtension f‖=‖f‖ :=
  (f.exists_norm_eq_domRestrict_eq_of_closed isClosed_closure).choose_spec.1

theorem closedDatumExtension_apply {Ω : Set E} (f : closure Ω →ᵇ ℝ)
    (x : E) (hx : x∈closure Ω) : closedDatumExtension f x=f ⟨x,hx⟩ := by
  exact congrArg (fun g : closure Ω →ᵇ ℝ => g ⟨x,hx⟩)
    (f.exists_norm_eq_domRestrict_eq_of_closed isClosed_closure).choose_spec.2

/-- Source agreement on the actual open domain preserves all H01 tests. -/
theorem isH01Poisson_source_congr {Ω : Set E} (hΩ : IsOpen Ω)
    {f g u : E → ℝ} (hu : IsH01Poisson Ω f u) (he : EqOn f g Ω) :
    IsH01Poisson Ω g u := by
  have hae : f =ᵐ[volume.restrict Ω] g := (ae_restrict_iff' hΩ.measurableSet).mpr
    (ae_of_all _ (fun x hx => he hx))
  refine ⟨hu.1,?_⟩
  intro w φ hφ wφ
  obtain ⟨hi,hv⟩ := hu.2 w φ hφ wφ
  have hp : (fun x => f x*φ x) =ᵐ[volume.restrict Ω] (fun x => g x*φ x) := by
    filter_upwards [hae] with x hx
    rw [hx]
  exact ⟨hi.congr hp,hv.trans (integral_congr_ae hp)⟩

theorem isH01Poisson_smul {Ω : Set E} (hΩ : IsOpen Ω) {f u : E → ℝ}
    (hu : IsH01Poisson Ω f u) (c : ℝ) :
    IsH01Poisson Ω (fun x => c*f x) (fun x => c*u x) := by
  refine ⟨hu.1.smul c,?_⟩
  intro w φ hφ wφ
  let wu := DeGiorgi.MemW1p.someWitness hu.1.1
  obtain ⟨hi,hv⟩ := hu.2 wu φ hφ wφ
  refine ⟨?_,?_⟩
  · simpa only [IntegrableOn,mul_assoc] using hi.const_mul c
  calc
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) w wφ := (identityCoeff_bilinear w wφ).symm
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) (wu.smul c) wφ :=
      DeGiorgi.bilinFormOfCoeff_eq_left hΩ _ w (wu.smul c) wφ
    _ = c*DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wu wφ :=
      DeGiorgi.bilinFormOfCoeff_smul_left c _ _ _
    _ = _ := by
      rw [identityCoeff_bilinear,hv,←integral_const_mul]
      simp only [mul_assoc]

theorem closed_datum_dirichlet_C1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃C : ℝ, 0<C ∧ ∀f : closure Ω →ᵇ ℝ, ∃P : E → ℝ,
      ContDiffOn ℝ 1 P (closure Ω) ∧ IsH01Poisson Ω (closedDatumExtension f) P ∧
      EqOn P (fun _ => 0) (frontier Ω) ∧
      ∀x∈closure Ω, |P x|+‖fderivWithin ℝ P (closure Ω) x‖≤C*‖f‖ := by
  obtain ⟨C,hC,hmain⟩ := bounded_forcing_dirichlet_C1 hΩ hb hgraph
  refine ⟨C,hC,?_⟩
  intro f
  obtain ⟨P,hPc,hP,hPb,hbound,_⟩ := hmain (closedDatumExtension f)
    (closedDatumExtension f).continuous.aestronglyMeasurable ‖f‖ (norm_nonneg _)
    (ae_of_all _ (fun x => by
      rw [←closedDatumExtension_norm f]
      exact (closedDatumExtension f).norm_coe_le_norm x))
  exact ⟨P,hPc,hP,hPb,hbound⟩

end RadialPower.ProjectedLinear
