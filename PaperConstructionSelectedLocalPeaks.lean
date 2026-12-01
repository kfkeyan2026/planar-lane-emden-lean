import ConstructionSelectedLocalPeaks
import PaperConstructionLocalPeakCanonical
import ConstructionPeakHeightPath

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Peak heights of the identical selected family; the witnesses are actual
interior local maxima, with a common rate uniform in the ratio and centers. -/
structure SelectedLocalPeaks {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) : Prop where
  height_rate : ∃ Q C : ℝ, P ≤ Q ∧ 0 < C ∧ ∀ p hp, Q ≤ p → ∀ κ : Icc k₀ k₁, ∀ i : Fin N,
    let t := (κ,Ξ p hp κ)
    ∃ xU xV : E,
      CoreLocalPeak ((A p hp).correctedU t) ((Ξ p hp κ : Fin N → E) i) ρ xU ∧
      CoreLocalPeak ((A p hp).correctedV t) ((Ξ p hp κ : Fin N → E) i) ρ xV ∧
      |(A p hp).correctedU t xU-Real.exp (1/(1+(κ : ℝ)))|+
        |(A p hp).correctedV t xV-Real.exp ((κ : ℝ)/(1+(κ : ℝ)))| ≤ C*(1+Real.log p)/p

theorem actual_selected_local_peaks {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hη : 0 < η) (hM : 0 < M)
    (hK : IsCompact K) (hinside : ∀ ξ ∈ K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K,∀ i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) : SelectedLocalPeaks A Ξ := by
  obtain ⟨Q,C,_hQ,hC,hrate⟩ := actual_family_local_peak_canonical_rate
    (Cc := Cc) (χ := χ) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hη hM hK hinside hsep
  refine ⟨max P Q,C,le_max_left _ _,hC,?_⟩
  intro p hp hpQ κ i t
  let a := A p hp
  obtain ⟨xU,hxU,xV,hxV,hlocU,hlocV,hmaxU,hmaxV,herr⟩ :=
    hrate p ((le_max_right P Q).trans hpQ) a t i
  refine ⟨xU,xV,⟨?_,hlocU,?_⟩,⟨?_,hlocV,?_⟩,?_⟩
  · simpa only [a.hdx] using hxU
  · simpa only [a.hdx] using hmaxU
  · simpa only [a.hdx] using hxV
  · simpa only [a.hdx] using hmaxV
  · simpa only [a.hdk] using herr

theorem SelectedLocalPeaks.path_peak_heights
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    {A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K}
    {Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K} (h : SelectedLocalPeaks A Ξ)
    {p : ℕ → ℝ} (hp : ∀ n,P ≤ p n) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀))
    (hκ₀ : 0 < κ₀) (i : Fin N) (xU xV : ℕ → E)
    (hpeaks : ∀ᶠ n in atTop,
      CoreLocalPeak ((A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)))
        ((Ξ (p n) (hp n) (κ n) : Fin N → E) i) ρ (xU n) ∧
      CoreLocalPeak ((A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)))
        ((Ξ (p n) (hp n) (κ n) : Fin N → E) i) ρ (xV n)) :
    Tendsto (fun n => (A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)) (xU n))
      atTop (𝓝 (Real.exp (1/(1+κ₀)))) ∧
    Tendsto (fun n => (A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)) (xV n))
      atTop (𝓝 (Real.exp (κ₀/(1+κ₀)))) := by
  obtain ⟨Q,C,_hQ,_hC,hrate⟩ := h.height_rate
  apply peak_height_path_limit (C := C) hpl hκ hκ₀
  filter_upwards [hpl.eventually (eventually_ge_atTop Q),hpeaks] with n hn hactual
  obtain ⟨u,v,hu,hv,herr⟩ := hrate (p n) (hp n) hn (κ n) i
  have heU : (A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)) (xU n) =
      (A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)) u :=
    le_antisymm (hu.maximum _ (ball_subset_closedBall hactual.1.inside))
      (hactual.1.maximum _ (ball_subset_closedBall hu.inside))
  have heV : (A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)) (xV n) =
      (A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)) v :=
    le_antisymm (hv.maximum _ (ball_subset_closedBall hactual.2.inside))
      (hactual.2.maximum _ (ball_subset_closedBall hv.inside))
  simpa only [heU,heV] using herr

end PlanarArxiv.Construction
