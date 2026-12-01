import PaperMulticoreUniformAllTails
import PaperMulticoreFullExtendedTightness
import PaperMulticoreFullOuterLimits
import PaperMulticoreFullC2Limits
import PaperMulticoreFullScalarLimits
import PaperMulticoreAllAtomQuantization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The literal conclusions of Lemma 5.15 on the original sequence.
No positivity condition on a finite prefix is part of this proposition. -/
structure MulticoreEntry (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (Z : ∀n,Solution D (p n) (q n))
    (F : Finset (closure D.region)) (ξ : closure D.region→ℕ→Plane)
    (ρ k₀ k₁ : ℝ) : Prop where
  centers : ∀a∈F,Tendsto (ξ a) atTop (𝓝 (a:Plane))
  scales : ∀a∈F,Tendsto (peakScale Z (ξ a)) atTop (𝓝 0)
  normalization : ∀a∈F,∀ᶠn in atTop,
    0<peakA Z (ξ a) n ∧ 0<peakB Z (ξ a) n ∧ 0<peakScale Z (ξ a) n ∧
    (peakScale Z (ξ a) n)^2*q n*(peakB Z (ξ a) n)^(p n)/peakA Z (ξ a) n=1 ∧
    (peakScale Z (ξ a) n)^2*p n*(peakA Z (ξ a) n)^(q n)/peakB Z (ξ a) n=1 ∧
    peakNormalizedV Z (ξ a) n 0=0 ∧ fderiv ℝ (peakNormalizedV Z (ξ a) n) 0=0
  scalar : ∀a∈F,Tendsto (peakScalarErrors Z (ξ a)) atTop (𝓝 (0,0,0))
  profile : ∀a∈F,∀R:ℝ,∀ε>0,∀ᶠn in atTop,∀y∈closedBall (0:Plane) R,
    pairJetDistance (peakNormalizedU Z (ξ a) n) (peakNormalizedV Z (ξ a) n)
      (canonicalU (q n/p n)) (canonicalV (q n/p n)) y<ε
  tightness : ∀a∈F,Tendsto (fun K=>Filter.limsup
    (fun n=>ENNReal.ofReal (peakSourceTail Z (ξ a) (2*ρ) n K)) atTop) atTop (𝓝 0)
  tails : ∀m:ℝ,2 < m→(∀κ∈Icc k₀ k₁,m<2*(1+κ) ∧ m<2*(1+κ⁻¹))→
    ∃C>0,∀ᶠn in atTop,∀a∈F,∀y:Plane,‖y‖≤ρ/peakScale Z (ξ a) n→
      peakNormalizedU Z (ξ a) n y≤C-m*Real.log (1+‖y‖) ∧
      peakNormalizedV Z (ξ a) n y≤C-m*Real.log (1+‖y‖) ∧
      (1+peakNormalizedV Z (ξ a) n y/p n)^(p n)≤C*(1+‖y‖)^(-m) ∧
      (1+peakNormalizedU Z (ξ a) n y/q n)^(q n)≤C*(1+‖y‖)^(-m)
  outer_smooth : ContDiffOn ℝ 1 (fun x=>∑a∈F,Perron.green D hg x a)
    (closure D.region \ (Subtype.val '' (F : Set (closure D.region))))
  outer : ∀S:Set Plane,IsCompact S→S⊆closure D.region→(∀a∈F,(a:Plane)∉S)→
    ∀ε>0,∀ᶠn in atTop,∀x∈S,outerC1Error D hg Z F n x<ε

end PlanarArxiv.Multicore
