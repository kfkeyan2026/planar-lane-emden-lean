import PaperTransportActualFarTailIdentity
import TransportExteriorTailSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_projected_sum_outer_identity {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ)
    (x : Plane) (hnear : ∀j,ξ j∈Ω ∧ x≠ξ j) :
    (∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU j x) =
      (∑j,(2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1)*
        massA (matchedProfile p κ (z j).2 hp hq)/(κ*p))*canonicalGreen hΩ hb hgraph (x,ξ j))+
      ∑j,(physicalRemainderU (matchedProfile p κ (z j).2 hp hq) (z j).1 (ξ j) x-RU j x) ∧
    (∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV j x) =
      (∑j,(2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1)*
        massB (matchedProfile p κ (z j).2 hp hq)/p)*canonicalGreen hΩ hb hgraph (x,ξ j))+
      ∑j,(physicalRemainderV (matchedProfile p κ (z j).2 hp hq) (z j).1 (ξ j) x-RV j x) := by
  have he (j : Fin n) := actual_projection_outer_tail hΩ hb hgraph p κ hp hq ξ z RU RV j x (hnear j).1 (hnear j).2
  have ht (j : Fin n) := matched_physical_tail_eq p κ (z j).2 (z j).1 hp hq (ξ j) x
  constructor
  · rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    linarith [(he j).1,(ht j).1]
  · rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    linarith [(he j).2,(ht j).2]

/-- The literal full sum of physical tails minus the same harmonic
remainders has true derivatives and preserves the small factor. -/
theorem actual_exterior_tail_sum_transport {n : ℕ}
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : ℝ→Fin n→Plane) (z : ℝ→Fin n→ℝ×ℝ)
    (RU RV : ℝ→Fin n→Plane→ℝ) (X : ℝ→Plane) (t₀ : ℝ)
    {Cr Ct e : ℝ} (hCr : 0≤Cr) (hCt : 0≤Ct) (he : 0≤e) :
    let tu := fun j t => physicalRemainderU (matchedProfile p κ (z t j).2 hp hq) (z t j).1 (ξ t j) (X t)
    let tv := fun j t => physicalRemainderV (matchedProfile p κ (z t j).2 hp hq) (z t j).1 (ξ t j) (X t)
    let ru := fun j t => RU t j (X t)
    let rv := fun j t => RV t j (X t)
    (∀j,DifferentiableAt ℝ (ru j) t₀) → (∀j,DifferentiableAt ℝ (rv j) t₀) →
    (∀j,DifferentiableAt ℝ (tu j) t₀) → (∀j,DifferentiableAt ℝ (tv j) t₀) →
    (∀j,|ru j t₀|+|rv j t₀|+|deriv (ru j) t₀|+|deriv (rv j) t₀|≤Cr*e) →
    (∀j,|tu j t₀|+|tv j t₀|+|deriv (tu j) t₀|+|deriv (tv j) t₀|≤Ct*e) →
    let U := fun t => ∑j,(tu j t-ru j t)
    let V := fun t => ∑j,(tv j t-rv j t)
    HasDerivAt U (deriv U t₀) t₀ ∧ HasDerivAt V (deriv V t₀) t₀ ∧
      |U t₀|+|V t₀|≤(n:ℝ)*(Ct+Cr)*e ∧
      |deriv U t₀|+|deriv V t₀|≤(n:ℝ)*(Ct+Cr)*e := by
  dsimp only
  intro hru hrv htu htv hR hT
  exact exterior_tail_sum_value_deriv_bound _ _ _ _ t₀ hCr hCt he hru hrv htu htv hR hT

end PlanarArxiv.Construction
