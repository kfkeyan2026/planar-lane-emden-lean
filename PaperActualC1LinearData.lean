import PaperActualKernelRegularity
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.Residual
open RadialPower.Geometric RadialPower.ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Continuous actual weak linear data with interior-C1 forcing. The parent
is exactly the supplied original-C2 matching background; no estimate,
normalization, inverse or target kernel conclusion is stored. -/
structure ActualC1LinearData {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ ρ H Cg Cr m : ℝ) (χ : ℝ→ℝ) (K : Set (Fin N→E))
    extends ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K where
  u : E→ℝ
  v : E→ℝ
  f : E→ℝ
  g : E→ℝ
  c : Fin N×Fin 2→ℝ
  hf : ContinuousOn f (closure Ω)
  hg : ContinuousOn g (closure Ω)
  hu : ContinuousOn u (closure Ω)
  hv : ContinuousOn v (closure Ω)
  hf1 : ContDiffOn ℝ 1 f Ω
  hg1 : ContDiffOn ℝ 1 g Ω
  hPu : IsH01Poisson Ω (fun x => projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
    (f x+matchedMultiplierSource χ p κ ξ z c x)) u
  hPv : IsH01Poisson Ω (fun x => projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
    (g x+matchedMultiplierSource χ p κ ξ z c x)) v
  horth : ∀ (i : Fin N) (j : Fin 2),(∫ x in Ω,
    translationTestingWeight χ (Real.exp (-(p*concentrationRate κ+(z i).1)))
      (ξ i) j x*(u x+v x))=0

namespace ActualC1LinearData
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {χ : ℝ→ℝ} {K : Set (Fin N→E)}

def sourceSize (d : ActualC1LinearData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K) (σ : ℝ) : ℝ :=
  starGauge Ω (residualWeight σ
    (fun j => Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ) d.f+
  starGauge Ω (residualWeight σ
    (fun j => Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ) d.g

theorem sourceSize_nonneg (d : ActualC1LinearData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K)
    (σ : ℝ) : 0≤d.sourceSize σ :=
  add_nonneg
    (continuous_datum_starGauge hb d.hf
      (fun x _ => (residualWeight_bounds σ _ _ (fun _ => Real.exp_pos _) x).1)).2.1
    (continuous_datum_starGauge hb d.hg
      (fun x _ => (residualWeight_bounds σ _ _ (fun _ => Real.exp_pos _) x).1)).2.1

/-- Classical regularity is derived from this actual data, rather than
added to its fields. Both components have the literal pointwise equations. -/
theorem classical (d : ActualC1LinearData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K)
    (hp2 : 2<d.p) (hq2 : 2<d.κ*d.p)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1) :
    ContDiffOn ℝ 1 d.u (closure Ω) ∧ ContDiffOn ℝ 1 d.v (closure Ω) ∧
    EqOn d.u (fun _ => 0) (frontier Ω) ∧ EqOn d.v (fun _ => 0) (frontier Ω) ∧
    ContDiffOn ℝ 2 d.u Ω ∧ ContDiffOn ℝ 2 d.v Ω ∧
      ∀ x∈Ω,-Laplacian.laplacian d.u x=d.toActualLinearBackground.potentialU x*d.v x+
          (d.f x+matchedMultiplierSource χ d.p d.κ d.ξ d.z d.c x) ∧
        -Laplacian.laplacian d.v x=d.toActualLinearBackground.potentialV x*d.u x+
          (d.g x+matchedMultiplierSource χ d.p d.κ d.ξ d.z d.c x) :=
  actual_projected_system_classical hΩ hb hgraph d.p d.κ d.hp d.hq hp2 hq2
    d.ξ d.z d.RU d.RV d.hspec hχ hnear d.c d.hf d.hg d.hf1 d.hg1 d.hPu d.hPv d.hu d.hv

end ActualC1LinearData

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N→E)}

/-- Exact conversion of the supplied actual weak solution. The background
is reused literally and no regularity conclusion is an extra premise. -/
def toC1Data (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ→ℝ) (f g u v : E→ℝ) (c : Fin N×Fin 2→ℝ)
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hf1 : ContDiffOn ℝ 1 f Ω) (hg1 : ContDiffOn ℝ 1 g Ω)
    (hs : d.Solution χ f g u v c) : ActualC1LinearData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K where
  toActualLinearBackground := d
  u := u
  v := v
  f := f
  g := g
  c := c
  hf := hf
  hg := hg
  hu := hs.hu
  hv := hs.hv
  hf1 := hf1
  hg1 := hg1
  hPu := hs.hPu
  hPv := hs.hPv
  horth := fun i j => hs.horth (i,j)

end ActualLinearBackground
end PlanarArxiv.Construction
