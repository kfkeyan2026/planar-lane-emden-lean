import PaperTransportActualSourceIdentity
import TransportCutoffCellDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section
open Set Filter RadialShooting
open scoped Topology BigOperators

namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport PlanarPDE.NormalizedBoundary

open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem uniform_actual_core_pair_source_transport {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η R E Cg Cr V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hσ : 0≤σ) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m - 2 - σ)
    (hR : 0≤R) (hE : 0≤E) (hCg : 0≤Cg) (hCr : 0≤Cr) (hV : 0≤V) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
    ∀hp : 1<p,∀hq : 1<κ*p,
    ∀ξ : ℝ→Fin n→Plane,∀z : ℝ→Fin n→ℝ×ℝ,
    ∀RU RV : ℝ→Fin n→Plane→ℝ,∀X : ℝ→Plane,∀i : Fin n,∀t₀ dL : ℝ,∀dP : ℝ×ℝ,
    |(z t₀ i).1|≤E → massRatioParameter globalSolution κ+(z t₀ i).2/p∈Icc l u →
    ‖X t₀-ξ t₀ i‖≤R →
    (∀ᶠt in 𝓝 t₀,X t∈closure Ω ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ t) (z t)=0 ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t)) →
    HasDerivAt (fun t=>p*concentrationRate κ+(z t i).1) dL t₀ →
    HasDerivAt (fun t=>matchedNormalizedPair p κ hp hq (ξ t) (z t) i (X t)) dP t₀ →
    |dL|≤V → |dP.1|+|dP.2|≤V →
    let EU:=fun t=>actualErrorU hΩ hb hgraph p κ (ξ t) (z t) i (X t)
    let EV:=fun t=>actualErrorV hΩ hb hgraph p κ (ξ t) (z t) i (X t)
    let rU:=fun t=>localRemainderU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) i (X t)
    let rV:=fun t=>localRemainderV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) i (X t)
    DifferentiableAt ℝ EU t₀ → DifferentiableAt ℝ EV t₀ →
    DifferentiableAt ℝ rU t₀ → DifferentiableAt ℝ rV t₀ →
    |EU t₀|+|EV t₀|≤Cg*‖X t₀-ξ t₀ i‖ →
    |deriv EU t₀|+|deriv EV t₀|≤Cg*‖X t₀-ξ t₀ i‖ →
    |rU t₀|+|rV t₀|≤Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p →
    |deriv rU t₀|+|deriv rV t₀|≤Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p →
    (|deriv (fun t=>(∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X t))^p-
      (max (matchedCellV p κ hp hq (ξ t) (z t) i (X t)) 0)^p) t₀|+
     |deriv (fun t=>(∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X t))^(κ*p)-
      (max (matchedCellU p κ hp hq (ξ t) (z t) i (X t)) 0)^(κ*p)) t₀|)/
        scaledBubbleWeight σ (Real.exp (-(p*concentrationRate κ+(z t₀ i).1))) (ξ t₀ i) (X t₀)
       ≤C*(Real.exp (-(p*concentrationRate κ)))^η/p := by
  obtain ⟨P, C, hP, hC, hsource⟩ :=
    uniform_unnormalized_transport_source
      hJ hk₀ hk hm hσ hη hη1 hηm hR hE hCg hCr hV
  refine ⟨P, C, hP, hC, ?_⟩
  intro p κ hpP hκ hp hq ξ z RU RV X i t₀ dL dP
    hell hs hx hnear hL hpair hdL hdP
  dsimp only
  intro hEU hEV hrU hrV herrors hderrors hrem hdrem
  let L : ℝ → ℝ := fun t => p*concentrationRate κ+(z t i).1
  let δ : ℝ := Real.exp (-L t₀)
  let r : ℝ := ‖X t₀-ξ t₀ i‖/δ
  let s : ℝ := massRatioParameter globalSolution κ+(z t₀ i).2/p
  let a : PowerSolution p (κ*p) s := matchedProfile p κ (z t₀ i).2 hp hq
  let v : ℝ → ℝ :=
    fun t => (matchedNormalizedPair p κ hp hq (ξ t) (z t) i (X t)).2
  let w : ℝ → ℝ :=
    fun t => (matchedNormalizedPair p κ hp hq (ξ t) (z t) i (X t)).1
  let EU : ℝ → ℝ :=
    fun t => actualErrorU hΩ hb hgraph p κ (ξ t) (z t) i (X t)
  let EV : ℝ → ℝ :=
    fun t => actualErrorV hΩ hb hgraph p κ (ξ t) (z t) i (X t)
  let rU : ℝ → ℝ :=
    fun t => localRemainderU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) i (X t)
  let rV : ℝ → ℝ :=
    fun t => localRemainderV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) i (X t)
  have hδ : 0 < δ := Real.exp_pos _
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) hδ.le
  have hrR : r ≤ R/δ := div_le_div_of_nonneg_right hx hδ.le
  have hδr : δ*r = ‖X t₀-ξ t₀ i‖ := by
    dsimp only [r]
    field_simp
  have hvt : v t₀ = a.v r := by
    simp only [v, matchedNormalizedPair, a, r, δ, L,
      Real.exp_neg, inv_inv, div_eq_mul_inv, mul_comm]
  have hwt : w t₀ = a.u r := by
    simp only [w, matchedNormalizedPair, a, r, δ, L,
      Real.exp_neg, inv_inv, div_eq_mul_inv, mul_comm]
  have hv : HasDerivAt v dP.2 t₀ := hpair.snd
  have hw : HasDerivAt w dP.1 t₀ := hpair.fst
  have hdV : |dP.2| ≤ V := by
    linarith [abs_nonneg dP.1]
  have hdU : |dP.1| ≤ V := by
    linarith [abs_nonneg dP.2]
  have he : |EU t₀|+|EV t₀| ≤ Cg*(δ*r) := by
    rw [hδr]
    exact herrors
  have hde : |deriv EU t₀|+|deriv EV t₀| ≤ Cg*(δ*r) := by
    rw [hδr]
    exact hderrors
  obtain ⟨_, _, htransport⟩ :=
    hsource p κ s (z t₀ i).1 hpP hκ hs hell
  have hbound := htransport a L v w EU EV rU rV r t₀
    dL dP.2 dP.1 (deriv EU t₀) (deriv EV t₀)
    (deriv rU t₀) (deriv rV t₀)
    hr hrR rfl hvt hwt hL hv hw
    hEU.hasDerivAt hEV.hasDerivAt hrU.hasDerivAt hrV.hasDerivAt
    hdL hdV hdU he hde hrem hdrem
  have hid := actual_projected_source_derivative_identity
    hΩ hb hgraph p κ hp hq ξ z RU RV X i t₀ hnear
  have hid' :
      deriv (fun t =>
        (∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq
          (ξ t) (z t) (RV t) j (X t))^p -
        (max (matchedCellV p κ hp hq (ξ t) (z t) i (X t)) 0)^p) t₀ =
        deriv (physicalSourceIncrement p (κ*p) L v
          (fun t => normalizedPerturbation p (amplitudeV p (κ*p) (L t))
            (EV t) (rV t))) t₀ ∧
      deriv (fun t =>
        (∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq
          (ξ t) (z t) (RU t) j (X t))^(κ*p) -
        (max (matchedCellU p κ hp hq (ξ t) (z t) i (X t)) 0)^(κ*p)) t₀ =
        deriv (physicalSourceIncrement (κ*p) p L w
          (fun t => normalizedPerturbation (κ*p) (amplitudeU p (κ*p) (L t))
            (EU t) (rU t))) t₀ := by
    simpa only [L, v, w, matchedNormalizedPair,
      actualNormalizedU, actualNormalizedV, EU, EV, rU, rV,
      Real.exp_neg, inv_inv] using hid
  rw [hid'.1, hid'.2]
  simpa only [scaledBubbleWeight, r, δ, L] using hbound

end PlanarArxiv.Construction
