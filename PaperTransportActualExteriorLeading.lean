import TransportAbsoluteCoefficients
import PaperTransportExteriorGreen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching Matching.C1Algebra MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal finite Green part of the projected U field. -/
def actualLeadingGreenU {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (x : Plane) : ℝ :=
  ∑ j, (2*Real.pi) * ((amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1)/(κ*p))*
    (shiftedCoefficient p κ (z j).2).1.1) * canonicalGreen hΩ hb hgraph (x,ξ j)

/-- The literal finite Green part of the projected V field. -/
def actualLeadingGreenV {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (x : Plane) : ℝ :=
  ∑ j, (2*Real.pi) * ((amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1)/p)*
    (shiftedCoefficient p κ (z j).2).1.2) * canonicalGreen hΩ hb hgraph (x,ξ j)

/-- Actual absolute projection coefficients and canonical kernels give the
true exterior value and transport derivative O(1/p), uniformly up to the
original boundary. The derivative is asserted at interior observation points. -/
theorem uniform_actual_exterior_leading_curves {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u E M ρ B : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hE : 0≤E) (hM : 0≤M)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ j, ξ j ∈ Ω) (hρ : 0<ρ) (hB : 0≤B) :
    ∃ P C : ℝ, 1<P ∧ 0<C ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
    ∀ ξ ∈ K, ∀ z : ℝ → Fin n → ℝ×ℝ, DifferentiableAt ℝ z 0 →
    (∀ j, |(z 0 j).1|≤E ∧ |(z 0 j).2|≤E) → ‖deriv z 0‖≤M →
    ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ x∈Ω, (∀ j, ρ≤‖x-ξ j‖) →
    ∀ W : Plane, ‖W‖≤B →
      BoundAt (fun t : ℝ => actualLeadingGreenU hΩ hb hgraph p κ (ξ+t • v) (z t) (x+t • W)) 0 (C/p) ∧
      BoundAt (fun t : ℝ => actualLeadingGreenV hΩ hb hgraph p κ (ξ+t • v) (z t) (x+t • W)) 0 (C/p) := by
  classical
  obtain ⟨P,D,hP,hD,hcoeff⟩ := uniform_actual_absolute_coefficient_curves hJ hk₀ hk hE hM
  have hkern : ∀ j : Fin n, ∃ A : ℝ, 0<A ∧ ∀ ξ∈K, ∀ x∈Ω, ρ≤‖x-ξ j‖ →
      ∀ a b : Plane, ‖a‖≤B → ‖b‖≤1 →
      BoundAt (fun t : ℝ => canonicalGreen hΩ hb hgraph (x+t • a,ξ j+t • b)) 0 A := by
    intro j
    obtain ⟨A,hA,ha⟩ := canonical_green_exterior_curve_bound hΩ hb hgraph hholder hα₀ hα₀1
      (hK.image (continuous_apply j)) (by rintro _ ⟨ξ,hξ,rfl⟩; exact hinside ξ hξ j) hρ hB
    exact ⟨A,hA,fun ξ hξ => ha (ξ j) ⟨ξ,hξ,rfl⟩⟩
  choose A hA hkern using hkern
  let C := 1+4*Real.pi*D*(∑ j, A j)
  have hsum : 0≤∑ j, A j := Finset.sum_nonneg (fun j _ => (hA j).le)
  refine ⟨P,C,hP,by dsimp [C]; positivity,?_⟩
  intro p κ hpP hκ ξ hξ z hz hzval hzvel v hv x hx hfar W hW
  have hp : 0<p := zero_lt_one.trans (hP.trans_le hpP)
  have hc := hcoeff p κ hpP hκ n z hz hzval hzvel
  have hg (j : Fin n) := hkern j ξ hξ x hx (hfar j) W (v j) hW ((norm_le_pi_norm v j).trans hv)
  have hsize : (∑ j, |2*Real.pi| *(2*(D/p)*A j)) ≤ C/p := by
    rw [abs_of_pos (by positivity : 0<2*Real.pi)]
    simp only [← Finset.mul_sum]
    apply (le_div_iff₀ hp).2
    dsimp [C]
    have he : (2*Real.pi*(2*(D/p)*(∑j,A j)))*p=4*Real.pi*D*(∑j,A j) := by field_simp; ring
    rw [he]
    linarith
  constructor
  · have hh := boundAt_sum Finset.univ
      (fun j t => (2*Real.pi)*((amplitudeU p (κ*p) (p*concentrationRate κ+(z t j).1)/(κ*p))*
        (shiftedCoefficient p κ (z t j).2).1.1)*canonicalGreen hΩ hb hgraph (x+t • W,ξ j+t • v j))
      (fun j => |2*Real.pi| *(2*(D/p)*A j)) 0 (fun j _ => by
        simpa only [mul_assoc] using boundAt_const_mul (2*Real.pi) (boundAt_mul (hc j).1 (hg j)))
    simpa only [actualLeadingGreenU,Pi.add_apply,Pi.smul_apply] using hh.mono hsize
  · have hh := boundAt_sum Finset.univ
      (fun j t => (2*Real.pi)*((amplitudeV p (κ*p) (p*concentrationRate κ+(z t j).1)/p)*
        (shiftedCoefficient p κ (z t j).2).1.2)*canonicalGreen hΩ hb hgraph (x+t • W,ξ j+t • v j))
      (fun j => |2*Real.pi| *(2*(D/p)*A j)) 0 (fun j _ => by
        simpa only [mul_assoc] using boundAt_const_mul (2*Real.pi) (boundAt_mul (hc j).2 (hg j)))
    simpa only [actualLeadingGreenV,Pi.add_apply,Pi.smul_apply] using hh.mono hsize

end PlanarArxiv.Construction
