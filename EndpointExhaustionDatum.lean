import EndpointExhaustionCompactBounds
import EndpointBoundedLipschitzCompact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Literal positive solutions and their attained physical-core maxima.
The scales and points are retained from the same actual construction. -/
structure EndpointPositiveDatum (Ω : Set E) (N : ℕ) (p κ : ℝ) where
  U : E → ℝ
  V : E → ℝ
  centers : Fin N → E
  scales : Fin N → ℝ
  radius : ℝ
  peakU : Fin N → E
  peakV : Fin N → E
  hp : 1 < p
  hq : 1 < κ*p
  radius_pos : 0 < radius
  scales_pos : ∀ i, 0 < scales i
  core_inside : ∀ i, ball (centers i) (4*radius) ⊆ Ω
  U_C2 : ContDiffOn ℝ 2 U Ω
  V_C2 : ContDiffOn ℝ 2 V Ω
  U_closed_C1 : ContDiffOn ℝ 1 U (closure Ω)
  V_closed_C1 : ContDiffOn ℝ 1 V (closure Ω)
  positive : ∀ x ∈ Ω, 0 < U x ∧ 0 < V x
  zero_boundary : ∀ x ∈ frontier Ω, U x = 0 ∧ V x = 0
  equation : ∀ x ∈ Ω, -Laplacian.laplacian U x = V x^p ∧
    -Laplacian.laplacian V x = U x^(κ*p)
  maximumU : ∀ i, CoreLocalPeak U (centers i) radius (peakU i)
  maximumV : ∀ i, CoreLocalPeak V (centers i) radius (peakV i)
  energy_identity :
    IntegrableOn (fun x => V x^(p+1)) Ω ∧
    IntegrableOn (fun x => U x^(κ*p+1)) Ω ∧
    IntegrableOn (fun x => ⟪DeGiorgi.smoothGradField U x,DeGiorgi.smoothGradField V x⟫_ℝ) Ω ∧
    p*(∫ x in Ω,⟪DeGiorgi.smoothGradField U x,DeGiorgi.smoothGradField V x⟫_ℝ)=
      p*(∫ x in Ω,V x^(p+1)) ∧
    p*(∫ x in Ω,V x^(p+1))=p*(∫ x in Ω,U x^(κ*p+1))

namespace EndpointCompactConstruction
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x}
  {k₀ k₁ : ℝ} {ξstar : Fin N → E}
  (F : EndpointCompactConstruction hΩ hb hgraph k₀ k₁ ξstar)

/-- Packaging does not select a new solution or a new maximum. -/
def toEndpointDatum (p : ℝ) (hp : F.P ≤ p) (κ : Icc k₀ k₁)
    (xU xV : Fin N → E)
    (hU : ∀ i, CoreLocalPeak ((F.A p hp).correctedU (κ,F.Ξ p hp κ))
      ((F.Ξ p hp κ : Fin N → E) i) F.ρ (xU i))
    (hV : ∀ i, CoreLocalPeak ((F.A p hp).correctedV (κ,F.Ξ p hp κ))
      ((F.Ξ p hp κ : Fin N → E) i) F.ρ (xV i)) :
    EndpointPositiveDatum Ω N p κ where
  U := (F.A p hp).correctedU (κ,F.Ξ p hp κ)
  V := (F.A p hp).correctedV (κ,F.Ξ p hp κ)
  centers := F.Ξ p hp κ
  scales := fun i => Real.exp (-(p*concentrationRate κ+
    (((F.A p hp).d (κ,F.Ξ p hp κ)).z i).1))
  radius := F.ρ
  peakU := xU
  peakV := xV
  hp := by simpa only [(F.A p hp).hdp] using ((F.A p hp).d (κ,F.Ξ p hp κ)).hp
  hq := by simpa only [(F.A p hp).hdp,(F.A p hp).hdk] using
    ((F.A p hp).d (κ,F.Ξ p hp κ)).hq
  radius_pos := F.hρ
  scales_pos := fun _ => Real.exp_pos _
  core_inside := F.hinside _ (F.Ξ p hp κ).property
  U_C2 := (F.selected p hp κ).2.2.2.2.1
  V_C2 := (F.selected p hp κ).2.2.2.2.2.1
  U_closed_C1 := ((F.A p hp).toCorrection F.hχ.continuous (κ,F.Ξ p hp κ)).correctedU_C1
  V_closed_C1 := ((F.A p hp).toCorrection F.hχ.continuous (κ,F.Ξ p hp κ)).correctedV_C1
  positive := (F.selected p hp κ).2.2.2.2.2.2.1
  zero_boundary := (F.selected p hp κ).2.2.2.2.2.2.2.1
  equation := (F.selected p hp κ).2.2.2.2.2.2.2.2
  maximumU := hU
  maximumV := hV
  energy_identity := F.energy.exact_energy p hp κ

end EndpointCompactConstruction

def EndpointScalarAccuracy {Ω : Set E} {N : ℕ} {p κ : ℝ}
    (D : EndpointPositiveDatum Ω N p κ) (ξstar : Fin N → E) (ε : ℝ) : Prop :=
  ‖D.centers-ξstar‖ < ε ∧
  (∀ i, |D.U (D.peakU i)-Real.exp (1/(1+κ))|+
    |D.V (D.peakV i)-Real.exp (κ/(1+κ))| < ε) ∧
  ∀ i, |Real.log (1/D.scales i)/endpointExponent p κ-1/4| < ε

def EndpointOuterAccuracy {Ω : Set E} {N : ℕ} {p κ : ℝ}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (D : EndpointPositiveDatum Ω N p κ) (ξstar : Fin N → E) (r ε : ℝ) : Prop :=
  let eU := fun x : E => endpointExponent p κ*D.U x-
    8*Real.pi*Real.exp (1/(1+κ))*(∑ i,canonicalGreen hΩ hb hgraph (x,ξstar i))
  let eV := fun x : E => endpointExponent p κ*D.V x-
    8*Real.pi*Real.exp (κ/(1+κ))*(∑ i,canonicalGreen hΩ hb hgraph (x,ξstar i))
  ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x-ξstar i‖) →
    ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
    ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ < ε

/-- The four measures appear in the original order: two sources, then two energies. -/
def EndpointPositiveDatum.density {Ω : Set E} {N : ℕ} {p κ : ℝ}
    (D : EndpointPositiveDatum Ω N p κ) (j : Fin 4) (x : E) : ℝ :=
  ![D.V x^p,D.U x^(κ*p),D.V x^(p+1),D.U x^(κ*p+1)] j

def endpointMassCoefficient (κ : ℝ) (j : Fin 4) : ℝ :=
  ![8*Real.pi*Real.exp (1/(1+κ)),8*Real.pi*Real.exp (κ/(1+κ)),
    8*Real.pi*Real.exp 1,8*Real.pi*Real.exp 1] j

/-- Uniform bounded-Lipschitz accuracy for the four literal physical densities. -/
def EndpointMeasureAccuracy {Ω : Set E} {N : ℕ} {p κ : ℝ}
    (D : EndpointPositiveDatum Ω N p κ) (ξstar : Fin N → E) (ε : ℝ) : Prop :=
  ∀ f : closure Ω →ᵇ ℝ, f ∈ EndpointExhaustion.boundedLipschitzTests (closure Ω) →
    ∀ j : Fin 4,
      |endpointExponent p κ*(∫ x in Ω,closedDatumExtension f x*D.density j x)-
        endpointMassCoefficient κ j*(∑ i,closedDatumExtension f (ξstar i))| < ε

end RadialPower.ReducedEquations
