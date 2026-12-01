import LinearGlobalMultiplierBound
import LinearCutoffAdjointTesting
import LinearActualTranslationPDE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set MeasureTheory RadialShooting
open scoped BigOperators
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear ProjectionWeak

def physicalMultiplierSource {n : ℕ} (p κ : ℝ) (ell : Fin n → ℝ)
    (χ : ℝ → ℝ) (ξ : Fin n → GramPlane) (c : Fin n × Fin 2 → ℝ) (x : GramPlane) : ℝ :=
  ∑ j : Fin n × Fin 2, c j * translationTestingWeight χ
    (Real.exp (-(p*concentrationRate κ+ell j.1))) (ξ j.1) j.2 x

def physicalTranslationU {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (L : ℝ) (ξ : GramPlane) (j : Fin 2) (x : GramPlane) : ℝ :=
  (p*Real.exp (-L))*fderiv ℝ
    (physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) (Real.exp (-L)) ξ a.u) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j)

def physicalTranslationV {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (L : ℝ) (ξ : GramPlane) (j : Fin 2) (x : GramPlane) : ℝ :=
  (p*Real.exp (-L))*fderiv ℝ
    (physicalRadialComponent (amplitudeV p (κ*p) L) p (Real.exp (-L)) ξ a.v) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j)

/-- Swapped testing of the actual finite cells against the genuine projected
weak equations. The finite multiplier product integrability and actual local
linearized equations are derived here, not supplied as target premises. -/
theorem actual_physical_adjoint_testing {n : ℕ} {p κ : ℝ}
    (hp : 2 < p) (hq : 2 < κ*p) (t ell : Fin n → ℝ)
    (a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p))
    {χ : ℝ → ℝ} (hχ : Continuous χ) {D R : ℝ} (hD : ∀ r, |χ r| ≤ D)
    (hcut : ∀ r, R ≤ r → χ r = 0) (Ω : Set GramPlane)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ξ : Fin n → GramPlane)
    (hχ2 : ∀ i, ContDiff ℝ 2 (fun x : GramPlane => χ ‖x-ξ i‖))
    (hχc : ∀ i, HasCompactSupport (fun x : GramPlane => χ ‖x-ξ i‖))
    (hχs : ∀ i, tsupport (fun x : GramPlane => χ ‖x-ξ i‖) ⊆ Ω)
    (hdis : Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)))
    (c : Fin n × Fin 2 → ℝ) {u v A B h₁ h₂ : GramPlane → ℝ}
    (hu : IsH01Poisson Ω (fun x => A x*v x+h₁ x+physicalMultiplierSource p κ ell χ ξ c x) u)
    (hv : IsH01Poisson Ω (fun x => B x*u x+h₂ x+physicalMultiplierSource p κ ell χ ξ c x) v)
    (i : Fin n × Fin 2) :
    let L := p*concentrationRate κ+ell i.1
    let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) (Real.exp (-L)) (ξ i.1) (a i.1).u
    let V := physicalRadialComponent (amplitudeV p (κ*p) L) p (Real.exp (-L)) (ξ i.1) (a i.1).v
    let Tu := physicalTranslationU (a i.1) L (ξ i.1) i.2
    let Tv := physicalTranslationV (a i.1) L (ξ i.1) i.2
    let cut := fun x : GramPlane => χ ‖x-ξ i.1‖
    let Err := fun x => u x*cut x*((κ*p)*(max (U x) 0)^(κ*p-1)-B x)*Tu x +
      v x*cut x*(p*(max (V x) 0)^(p-1)-A x)*Tv x +
      u x*cutoffCommutator cut Tv x + v x*cutoffCommutator cut Tu x -
      h₁ x*cut x*Tv x-h₂ x*cut x*Tu x
    IntegrableOn Err Ω ∧ (∫ x in Ω,physicalMultiplierSource p κ ell χ ξ c x *
      physicalTranslationTest (a i.1) χ L (ξ i.1) i.2 x) = ∫ x in Ω,Err x := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := by nlinarith
  have hT := actual_physical_translations_PDE (a i.1) hp hq
    (p*concentrationRate κ+ell i.1) (ξ i.1) (EuclideanSpace.basisFun (Fin 2) ℝ i.2)
  dsimp only at hT
  exact coupled_weak_cutoff_adjoint_identity hΩ hb hu hv (hχ2 i.1) (hχc i.1) (hχs i.1)
    hT.1 hT.2.1 (fun x => (hT.2.2 x).1) (fun x => (hT.2.2 x).2)
    (global_testing_product_integrable hp0 hk0 t ell a hχ hD hcut Ω ξ hdis c i)

end RadialPower.LinearInverse
