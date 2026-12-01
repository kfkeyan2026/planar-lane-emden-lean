import ProjectionWeakAlgebra
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace RadialPower.ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Scalar multiplication preserves the original variational equation for
every weak-gradient witness, including its genuine source integrability. -/
theorem IsH01Poisson.const_mul {Ω:Set E} (hΩ:IsOpen Ω) {f u:E→ℝ}
    (hu:IsH01Poisson Ω f u) (a:ℝ) :
    IsH01Poisson Ω (fun x=>a*f x) (fun x=>a*u x) := by
  let wu:=DeGiorgi.MemW1p.someWitness hu.1.1
  refine ⟨DeGiorgi.MemW01p.smul a hu.1,?_⟩
  intro w φ hφ wφ
  have hh:=hu.2 wu φ hφ wφ
  refine ⟨?_,?_⟩
  · change Integrable (fun x=>a*f x*φ x) (volume.restrict Ω)
    simpa only [mul_assoc] using hh.1.const_mul a
  · rw [←identityCoeff_bilinear,
      DeGiorgi.bilinFormOfCoeff_eq_left hΩ (identityCoeff Ω) w (wu.smul a) wφ,
      DeGiorgi.bilinFormOfCoeff_smul_left,identityCoeff_bilinear,hh.2]
    rw [←integral_const_mul]
    congr 1
    funext x
    ring

end RadialPower.ProjectionWeak
