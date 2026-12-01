import TransportActualSourceIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology BigOperators
namespace RadialPower.Residual
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original local projected source difference has the transport bound
from the actual unnormalized geometric/remainder curves. Actual matching,
positive projected sums, amplitude derivatives, and source derivatives are
all connected inside the proof. -/
theorem uniform_actual_core_source_transport {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η R M Cg Cr V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hV : 0 ≤ V) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
      ∀ ξ : ℝ → Fin n → Plane, ∀ z : ℝ → Fin n → ℝ×ℝ,
      ∀ RU RV : ℝ → Fin n → Plane → ℝ, ∀ X : ℝ → Plane, ∀ i : Fin n, ∀ t₀ : ℝ,
      (∀ᶠ t in 𝓝 t₀, X t ∈ closure Ω ∧
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x,y)) (ξ t) (z t) = 0 ∧
        ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t)) →
      |(z t₀ i).1| ≤ M →
      massRatioParameter globalSolution κ+(z t₀ i).2/p ∈ Icc l u →
      ‖X t₀-ξ t₀ i‖ ≤ R →
      let L := fun t => p*concentrationRate κ+(z t i).1
      let r := fun t => (Real.exp (-L t))⁻¹*‖X t-ξ t i‖
      let v := fun t => (matchedProfile p κ (z t i).2 hp hq).v (r t)
      let w := fun t => (matchedProfile p κ (z t i).2 hp hq).u (r t)
      let EU := fun t => actualErrorU hΩ hb hgraph p κ (ξ t) (z t) i (X t)
      let EV := fun t => actualErrorV hΩ hb hgraph p κ (ξ t) (z t) i (X t)
      let eu := fun t => localRemainderU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) i (X t)
      let ev := fun t => localRemainderV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) i (X t)
      let ε := Real.exp (-(p*concentrationRate κ))
      ∀ dL dV dU dEU dEV deu dev : ℝ,
      HasDerivAt L dL t₀ → HasDerivAt v dV t₀ → HasDerivAt w dU t₀ →
      HasDerivAt EU dEU t₀ → HasDerivAt EV dEV t₀ →
      HasDerivAt eu deu t₀ → HasDerivAt ev dev t₀ →
      |dL| ≤ V → |dV| ≤ V → |dU| ≤ V →
      |EU t₀|+|EV t₀| ≤ Cg*‖X t₀-ξ t₀ i‖ → |dEU|+|dEV| ≤ Cg*‖X t₀-ξ t₀ i‖ →
      |eu t₀|+|ev t₀| ≤ Cr*ε^(m-2)/p → |deu|+|dev| ≤ Cr*ε^(m-2)/p →
      (|deriv (fun t => (∑ j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X t))^p-
          (max (matchedCellV p κ hp hq (ξ t) (z t) i (X t)) 0)^p) t₀|+
        |deriv (fun t => (∑ j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X t))^(κ*p)-
          (max (matchedCellU p κ hp hq (ξ t) (z t) i (X t)) 0)^(κ*p)) t₀|)/
        scaledBubbleWeight σ (Real.exp (-L t₀)) (ξ t₀ i) (X t₀) ≤ C*ε^η/p := by
  obtain ⟨P,C,hP,hC,hSource⟩ := uniform_unnormalized_transport_source
    hJ hk₀ hk hm hσ hη hη1 hηm hR hM hCg hCr hV
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ hp hq ξ z RU RV X i t₀ hnear hell hs hdist
  dsimp only
  intro dL dV dU dEU dEV deu dev hL hv hw hEU hEV heu hev hdL hdV hdU hE hdE hRem hdRem
  let L := fun t => p*concentrationRate κ+(z t i).1
  let δ := Real.exp (-L t₀)
  let r := fun t => (Real.exp (-L t))⁻¹*‖X t-ξ t i‖
  let a := matchedProfile p κ (z t₀ i).2 hp hq
  have hδ : 0 < δ := Real.exp_pos _
  have hr0 : 0 ≤ r t₀ := mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)
  have hdr : δ*r t₀ = ‖X t₀-ξ t₀ i‖ := by dsimp [r,δ]; field_simp
  have hrR : r t₀ ≤ R/δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm (r t₀) δ,hdr]
    exact hdist
  have he := hSource p κ _ (z t₀ i).1 hpP hκ hs hell
  have hbound := he.2.2 a L
    (fun t => (matchedProfile p κ (z t i).2 hp hq).v (r t))
    (fun t => (matchedProfile p κ (z t i).2 hp hq).u (r t))
    (fun t => actualErrorU hΩ hb hgraph p κ (ξ t) (z t) i (X t))
    (fun t => actualErrorV hΩ hb hgraph p κ (ξ t) (z t) i (X t))
    (fun t => localRemainderU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) i (X t))
    (fun t => localRemainderV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) i (X t))
    (r t₀) t₀ dL dV dU dEU dEV deu dev hr0 hrR rfl rfl rfl
    hL hv hw hEU hEV heu hev hdL hdV hdU
    (by simpa only [← hdr] using hE) (by simpa only [← hdr] using hdE) hRem hdRem
  have hid := actual_projected_source_derivative_identity hΩ hb hgraph p κ hp hq ξ z RU RV X i t₀ hnear
  dsimp only at hid
  rw [hid.1,hid.2]
  simpa only [scaledBubbleWeight,actualNormalizedU,actualNormalizedV,L,r,δ,
    div_eq_mul_inv,mul_comm] using hbound

end RadialPower.Residual
