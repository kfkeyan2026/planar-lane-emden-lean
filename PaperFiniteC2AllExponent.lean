import PaperC2SmallSlope
import LinearPhysicalSmallSlopePatch
import LinearInteriorHigherExponent
import LinearHigherCompactClosure
import PaperActualFirstHigherExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open scoped NNReal
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionBoundaryGeometry ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every actual point of the original closure has a genuine physical
higher-exponent patch. Tangent alignment, small slope, localization, and
weak first-order bounds are all derived from the original data. -/
theorem finite_C2_continuous_poisson_even_patch_at
    (n : ℕ) (hn : 1 ≤ n) [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {x : E} (hx : x ∈ closure Ω) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ {f P : E → ℝ}, ContinuousOn f (closure Ω) →
        ProjectionWeak.IsH01Poisson Ω f P → ContinuousOn P (closure Ω) →
        ∃ wP : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U),SecondWitnessAtExponent (2*n : ℕ) wP := by
  have hex : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
        MemLp f (2*n : ℕ) (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
        ∀ w : DeGiorgi.MemW1pWitness 2 P Ω,WitnessAtExponent (2*n : ℕ) w →
          ∃ wP : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U),SecondWitnessAtExponent (2*n : ℕ) wP := by
    by_cases hxi : x ∈ Ω
    · exact original_interior_higher_patch_even n hn hΩ hxi
    · have hxb : x ∈ frontier Ω := by
        rw [frontier,hΩ.interior_eq]
        exact ⟨hx,hxi⟩
      obtain ⟨δ,hδ,_,hpatch⟩ := physical_small_slope_poisson_patch_even n hn
      obtain ⟨e,χ,hχ,hc,hs,_,_,hzero,R,hR,hdom⟩ :=
        BoundaryGeometry.finite_C2_small_slope_chart (hgraph x hxb) hδ
      obtain ⟨U,hU,hxU,hreg⟩ := hpatch e x hΩ hχ hc hs hR hdom
      exact ⟨U,hU,by simpa only [hzero] using hxU,hreg⟩
  obtain ⟨U,hU,hxU,hreg⟩ := hex
  refine ⟨U,hU,hxU,?_⟩
  intro f P hf hP hPc
  let w := hP.1.1.someWitness
  exact hreg (continuousOn_closure_memLp_any hΩ hb hf 2)
    (continuousOn_closure_memLp_any hΩ hb hf (2*n : ℕ)) hP w
    (continuous_poisson_firstAtExponent hΩ hb hgraph hf hP hPc w (2*n : ℕ))

/-- The actual continuous-data Dirichlet solution on a original C2 domain
belongs to every finite W2,r space. The true higher Hessians are produced
by the PDE and genuine physical charts, then finitely glued. -/
theorem finite_C2_continuous_poisson_global_W2_all {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (hu : ProjectionWeak.IsH01Poisson Ω f u) (huc : ContinuousOn u (closure Ω))
    {r : ℝ} (hr : 1 < r) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal r) u Ω := by
  apply memWkp_two_all_finite_of_local_even hΩ hb.isCompact_closure _ hr
  intro n hn x hx
  let : Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*n by omega)⟩
  obtain ⟨U,hU,hxU,hreg⟩ := finite_C2_continuous_poisson_even_patch_at n hn hΩ hb hgraph hx
  exact ⟨U,hU,hxU,hreg hf hu huc⟩

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}

/-- The identical original u, v, multipliers and matched background have
genuine W2,r regularity for all finite r>1. No alternative branch is selected. -/
theorem solution_memWkp_all_exponents
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ),χ s=1)
    {f g u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c) {r : ℝ} (hr : 1 < r) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal r) u Ω ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal r) v Ω := by
  obtain ⟨hF,hG⟩ := d.solution_sources_continuous hχ hnear hf hg hs
  exact ⟨finite_C2_continuous_poisson_global_W2_all hΩ hb hgraph hF hs.hPu hs.hu hr,
    finite_C2_continuous_poisson_global_W2_all hΩ hb hgraph hG hs.hPv hs.hv hr⟩

end ActualLinearBackground
end PlanarArxiv.Construction
