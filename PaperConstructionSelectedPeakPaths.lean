import PaperConstructionSelectedLocalPeaks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Along any allowed parameter path, actual core-local maxima can be
selected and their heights tend to the two literal limiting amplitudes. -/
theorem SelectedLocalPeaks.exists_path_peaks
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    {A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K}
    {Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K} (h : SelectedLocalPeaks A Ξ)
    {p : ℕ → ℝ} (hp : ∀ n,P ≤ p n) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀))
    (hκ₀ : 0 < κ₀) (i : Fin N) :
    ∃ xU xV : ℕ → E,
      (∀ᶠ n in atTop,
        CoreLocalPeak ((A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)))
          ((Ξ (p n) (hp n) (κ n) : Fin N → E) i) ρ (xU n) ∧
        CoreLocalPeak ((A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)))
          ((Ξ (p n) (hp n) (κ n) : Fin N → E) i) ρ (xV n)) ∧
      Tendsto (fun n => (A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)) (xU n))
        atTop (𝓝 (Real.exp (1/(1+κ₀)))) ∧
      Tendsto (fun n => (A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)) (xV n))
        atTop (𝓝 (Real.exp (κ₀/(1+κ₀)))) := by
  classical
  obtain ⟨Q,C,_hQ,_hC,hrate⟩ := h.height_rate
  have hex : ∀ n : ℕ,∃ u v : E,Q ≤ p n →
      CoreLocalPeak ((A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)))
        ((Ξ (p n) (hp n) (κ n) : Fin N → E) i) ρ u ∧
      CoreLocalPeak ((A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)))
        ((Ξ (p n) (hp n) (κ n) : Fin N → E) i) ρ v := by
    intro n
    by_cases hn : Q ≤ p n
    · obtain ⟨u,v,hu,hv,_herr⟩ := hrate (p n) (hp n) hn (κ n) i
      exact ⟨u,v,fun _ => ⟨hu,hv⟩⟩
    · exact ⟨0,0,fun hh => False.elim (hn hh)⟩
  choose xU xV hx using hex
  have hpeaks := (hpl.eventually (eventually_ge_atTop Q)).mono hx
  exact ⟨xU,xV,hpeaks,h.path_peak_heights hp hpl κ hκ hκ₀ i xU xV hpeaks⟩

end PlanarArxiv.Construction
