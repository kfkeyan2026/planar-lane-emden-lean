import PaperTransportActualFarTailIdentity
import TransportLocalTailSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem local_remainder_physical_tail_identity {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ)
    (i : Fin n) (x : Plane)
    (hnear : ∀j∈Finset.univ.erase i, ξ j∈Ω ∧ x≠ξ j) :
    localRemainderU hΩ hb hgraph p κ hp hq ξ z RU i x =
      -RU i x+∑j∈Finset.univ.erase i,
        (physicalRemainderU (matchedProfile p κ (z j).2 hp hq) (z j).1 (ξ j) x-RU j x) ∧
    localRemainderV hΩ hb hgraph p κ hp hq ξ z RV i x =
      -RV i x+∑j∈Finset.univ.erase i,
        (physicalRemainderV (matchedProfile p κ (z j).2 hp hq) (z j).1 (ξ j) x-RV j x) := by
  have he (j : Fin n) (hj : j∈Finset.univ.erase i) :=
    actual_projection_outer_tail hΩ hb hgraph p κ hp hq ξ z RU RV j x (hnear j hj).1 (hnear j hj).2
  have ht (j : Fin n) := matched_physical_tail_eq p κ (z j).2 (z j).1 hp hq (ξ j) x
  constructor
  · dsimp only [localRemainderU]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact (he j hj).1.trans (congrArg (fun a : ℝ => a-RU j x) (ht j).1.symm)
  · dsimp only [localRemainderV]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact (he j hj).2.trans (congrArg (fun a : ℝ => a-RV j x) (ht j).2.symm)

/-- Literal local remainders inherit their value and true derivative bounds
from the same harmonic remainders and the actual other-bubble radial tails. -/
theorem local_remainder_transport_from_tail_and_harmonic {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : ℝ→Fin n→Plane) (z : ℝ→Fin n→ℝ×ℝ)
    (RU RV : ℝ→Fin n→Plane→ℝ) (X : ℝ→Plane) (i : Fin n) (t₀ : ℝ)
    {Cr Ct e : ℝ} (hCr : 0≤Cr) (hCt : 0≤Ct) (he : 0≤e)
    (hnear : ∀ᶠ t in 𝓝 t₀, ∀j∈Finset.univ.erase i, ξ t j∈Ω ∧ X t≠ξ t j) :
    let tu := fun j t => physicalRemainderU (matchedProfile p κ (z t j).2 hp hq) (z t j).1 (ξ t j) (X t)
    let tv := fun j t => physicalRemainderV (matchedProfile p κ (z t j).2 hp hq) (z t j).1 (ξ t j) (X t)
    let ru := fun j t => RU t j (X t)
    let rv := fun j t => RV t j (X t)
    (∀j, DifferentiableAt ℝ (ru j) t₀) → (∀j,DifferentiableAt ℝ (rv j) t₀) →
    (∀j∈Finset.univ.erase i,DifferentiableAt ℝ (tu j) t₀) →
    (∀j∈Finset.univ.erase i,DifferentiableAt ℝ (tv j) t₀) →
    (∀j, |ru j t₀|+|rv j t₀|+|deriv (ru j) t₀|+|deriv (rv j) t₀|≤Cr*e) →
    (∀j∈Finset.univ.erase i,|tu j t₀|+|tv j t₀|+|deriv (tu j) t₀|+|deriv (tv j) t₀|≤Ct*e) →
    let U := fun t => localRemainderU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) i (X t)
    let V := fun t => localRemainderV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) i (X t)
    HasDerivAt U (deriv U t₀) t₀ ∧ HasDerivAt V (deriv V t₀) t₀ ∧
      |U t₀|+|V t₀|≤(Cr+n*(Ct+Cr))*e ∧
      |deriv U t₀|+|deriv V t₀|≤(Cr+n*(Ct+Cr))*e := by
  dsimp only
  intro hru hrv htu htv hR hT
  let tu := fun j t => physicalRemainderU (matchedProfile p κ (z t j).2 hp hq) (z t j).1 (ξ t j) (X t)
  let tv := fun j t => physicalRemainderV (matchedProfile p κ (z t j).2 hp hq) (z t j).1 (ξ t j) (X t)
  let ru := fun j t => RU t j (X t)
  let rv := fun j t => RV t j (X t)
  have hh := local_tail_remainder_value_deriv_bound i tu tv ru rv t₀ hCr hCt he hru hrv htu htv hR hT
  have heU : (fun t => localRemainderU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) i (X t)) =ᶠ[𝓝 t₀]
      (fun t => -ru i t+∑j∈Finset.univ.erase i,(tu j t-ru j t)) := by
    filter_upwards [hnear] with t ht
    exact (local_remainder_physical_tail_identity hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) i (X t) ht).1
  have heV : (fun t => localRemainderV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) i (X t)) =ᶠ[𝓝 t₀]
      (fun t => -rv i t+∑j∈Finset.univ.erase i,(tv j t-rv j t)) := by
    filter_upwards [hnear] with t ht
    exact (local_remainder_physical_tail_identity hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) i (X t) ht).2
  refine ⟨(hh.1.congr_of_eventuallyEq heU).differentiableAt.hasDerivAt,
    (hh.2.1.congr_of_eventuallyEq heV).differentiableAt.hasDerivAt,?_,?_⟩
  · rw [heU.eq_of_nhds,heV.eq_of_nhds]
    exact hh.2.2.1
  · rw [heU.deriv_eq,heV.deriv_eq]
    exact hh.2.2.2

end PlanarArxiv.Construction
