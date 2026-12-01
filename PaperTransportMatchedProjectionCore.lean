import TransportCoreProjectionCalculus
import PaperConstructionMatchedCells

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Differentiate the literal sum of the matched projected cells through its
actual matching identity, valid on a neighborhood of the chosen parameter.
Every input derivative is of the original named cell, error or remainder. -/
theorem matched_projection_core_hasDerivAt {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ v : Fin n → Plane) (z : ℝ → Fin n → ℝ×ℝ)
    (RU RV : ℝ → Fin n → Plane → ℝ) (i : Fin n) (x : Plane)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, matchingSystem p κ (canonicalRobin hΩ hb hgraph)
      (fun a b => canonicalGreen hΩ hb hgraph (a,b)) (ξ+t • v) (z t)=0)
    (DL DCU DCV DEU DEV DRU DRV : ℝ)
    (hL : HasDerivAt (fun t => p*concentrationRate κ+(z t i).1) DL 0)
    (hCU : HasDerivAt (fun t => matchedCellU p κ hp hq (ξ+t • v) (z t) i (x+t • v i)) DCU 0)
    (hCV : HasDerivAt (fun t => matchedCellV p κ hp hq (ξ+t • v) (z t) i (x+t • v i)) DCV 0)
    (hEU : HasDerivAt (fun t => actualErrorU hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i)) DEU 0)
    (hEV : HasDerivAt (fun t => actualErrorV hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i)) DEV 0)
    (hRU : HasDerivAt (fun t => localRemainderU hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) i (x+t • v i)) DRU 0)
    (hRV : HasDerivAt (fun t => localRemainderV hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RV t) i (x+t • v i)) DRV 0) :
    HasDerivAt (fun t : ℝ => ∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) j (x+t • v i))
      (DCU+amplitudeU p (κ*p) (p*concentrationRate κ+(z 0 i).1)/(κ*p)*
        ((2*(p+1)/(p*(κ*p)-1)*DL)*actualErrorU hΩ hb hgraph p κ ξ (z 0) i x+DEU)+DRU) 0 ∧
    HasDerivAt (fun t : ℝ => ∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RV t) j (x+t • v i))
      (DCV+amplitudeV p (κ*p) (p*concentrationRate κ+(z 0 i).1)/p*
        ((2*(κ*p+1)/(p*(κ*p)-1)*DL)*actualErrorV hΩ hb hgraph p κ ξ (z 0) i x+DEV)+DRV) 0 := by
  have heU : (fun t : ℝ => ∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) j (x+t • v i)) =ᶠ[𝓝 0]
      (fun t => matchedCellU p κ hp hq (ξ+t • v) (z t) i (x+t • v i)+
        amplitudeU p (κ*p) (p*concentrationRate κ+(z t i).1)/(κ*p)*
          actualErrorU hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i)+
        localRemainderU hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) i (x+t • v i)) := by
    filter_upwards [hm] with t ht
    exact (actual_matched_sum_identity hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) (RV t) ht i (x+t • v i)).1
  have heV : (fun t : ℝ => ∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RV t) j (x+t • v i)) =ᶠ[𝓝 0]
      (fun t => matchedCellV p κ hp hq (ξ+t • v) (z t) i (x+t • v i)+
        amplitudeV p (κ*p) (p*concentrationRate κ+(z t i).1)/p*
          actualErrorV hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i)+
        localRemainderV hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RV t) i (x+t • v i)) := by
    filter_upwards [hm] with t ht
    exact (actual_matched_sum_identity hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) (RV t) ht i (x+t • v i)).2
  obtain ⟨hu,hv⟩ := Residual.physical_core_projection_hasDerivAt hL hCU hCV hEU hEV hRU hRV
  constructor
  · simpa only [zero_smul,add_zero] using hu.congr_of_eventuallyEq heU
  · simpa only [zero_smul,add_zero] using hv.congr_of_eventuallyEq heV

/-- Quantitative consequence for the same literal projected sum. The cell,
centered error and local remainder bounds are exactly the upstream estimates;
no bound on the projected sum or its derivative is assumed. -/
theorem matched_projection_core_derivative_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ v : Fin n → Plane) (z : ℝ → Fin n → ℝ×ℝ)
    (RU RV : ℝ → Fin n → Plane → ℝ) (i : Fin n) (x : Plane)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, matchingSystem p κ (canonicalRobin hΩ hb hgraph)
      (fun a b => canonicalGreen hΩ hb hgraph (a,b)) (ξ+t • v) (z t)=0)
    (DL DCU DCV DEU DEV DRU DRV : ℝ)
    (hL : HasDerivAt (fun t => p*concentrationRate κ+(z t i).1) DL 0)
    (hCU : HasDerivAt (fun t => matchedCellU p κ hp hq (ξ+t • v) (z t) i (x+t • v i)) DCU 0)
    (hCV : HasDerivAt (fun t => matchedCellV p κ hp hq (ξ+t • v) (z t) i (x+t • v i)) DCV 0)
    (hEU : HasDerivAt (fun t => actualErrorU hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i)) DEU 0)
    (hEV : HasDerivAt (fun t => actualErrorV hΩ hb hgraph p κ (ξ+t • v) (z t) i (x+t • v i)) DEV 0)
    (hRU : HasDerivAt (fun t => localRemainderU hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) i (x+t • v i)) DRU 0)
    (hRV : HasDerivAt (fun t => localRemainderV hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RV t) i (x+t • v i)) DRV 0)    {H V E K Cr : ℝ} (hp2 : 2≤p) (hq2 : 2≤κ*p)
    (hH : 0≤H) (hV : 0≤V) (hE : 0≤E) (hK : 0≤K) (hCr : 0≤Cr)
    (hDL : |DL|≤V)
    (hAU : amplitudeU p (κ*p) (p*concentrationRate κ+(z 0 i).1)/(κ*p)≤H/p)
    (hAV : amplitudeV p (κ*p) (p*concentrationRate κ+(z 0 i).1)/p≤H/p)
    (hE0 : |actualErrorU hΩ hb hgraph p κ ξ (z 0) i x|+
      |actualErrorV hΩ hb hgraph p κ ξ (z 0) i x|≤E)
    (hE1 : |DEU|+|DEV|≤E) (hcell : |DCU|+|DCV|≤K/p) (hrem : |DRU|+|DRV|≤Cr/p) :
    let PU := fun t : ℝ => ∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RU t) j (x+t • v i)
    let PV := fun t : ℝ => ∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z t) (RV t) j (x+t • v i)
    HasDerivAt PU (deriv PU 0) 0 ∧ HasDerivAt PV (deriv PV 0) 0 ∧
      |deriv PU 0|+|deriv PV 0|≤(K+H*(2*V+1)*E+Cr)/p := by
  dsimp only
  obtain ⟨hu,hv⟩ := matched_projection_core_hasDerivAt hΩ hb hgraph p κ hp hq ξ v z RU RV i x hm
    DL DCU DCV DEU DEV DRU DRV hL hCU hCV hEU hEV hRU hRV
  refine ⟨hu.differentiableAt.hasDerivAt,hv.differentiableAt.hasDerivAt,?_⟩
  rw [hu.deriv,hv.deriv]
  obtain ⟨hca,hcb⟩ := Residual.amplitude_curve_log_bound hp2 hq2 hV hDL
  exact Residual.core_projection_pair_derivative_bound (by linarith)
    (div_nonneg (Real.exp_pos _).le (by linarith))
    (div_nonneg (Real.exp_pos _).le (by linarith))
    hH (by positivity) hE hK hCr hAU hAV hca hcb hE0 hE1 hcell hrem
end PlanarArxiv.Construction
