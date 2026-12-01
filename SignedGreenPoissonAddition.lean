import SignedGreenHarmonicCorrection
import ProjectionClassicalPointwisePoisson
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Addition preserves the actual all-H01 weak equation and genuine trace. -/
theorem isH01Poisson_add {Ω : Set E} (hΩ : IsOpen Ω) {f g u v : E → ℝ}
    (hu : IsH01Poisson Ω f u) (hv : IsH01Poisson Ω g v) :
    IsH01Poisson Ω (fun x => f x+g x) (fun x => u x+v x) := by
  refine ⟨hu.1.add hv.1,?_⟩
  intro w φ hφ wφ
  let wu := DeGiorgi.MemW1p.someWitness hu.1.1
  let wv := DeGiorgi.MemW1p.someWitness hv.1.1
  obtain ⟨hfi,hfe⟩ := hu.2 wu φ hφ wφ
  obtain ⟨hgi,hge⟩ := hv.2 wv φ hφ wφ
  refine ⟨?_,?_⟩
  · convert hfi.add hgi using 1 <;> first | rfl | (ext x; exact add_mul (f x) (g x) (φ x))
  calc
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) w wφ := (identityCoeff_bilinear w wφ).symm
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) (wu.add wv) wφ :=
      DeGiorgi.bilinFormOfCoeff_eq_left hΩ _ w (wu.add wv) wφ
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wu wφ +
        DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wv wφ := DeGiorgi.bilinFormOfCoeff_add_left _ _ _ _
    _ = _ := by
      rw [identityCoeff_bilinear,identityCoeff_bilinear,hfe,hge,← integral_add hfi hgi]
      simp only [add_mul]

theorem continuous_dirichlet_representatives_unique {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f u v : E → ℝ}
    (hu : IsH01Poisson Ω f u) (hv : IsH01Poisson Ω f v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω)) :
    EqOn u v (closure Ω) :=
  continuous_weak_representatives_unique_on_closure hΩ huc hvc
    (hu.ae_unique hΩ hb hv) Filter.EventuallyEq.rfl

end RadialPower.SignedGreen
