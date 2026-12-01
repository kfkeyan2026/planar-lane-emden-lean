import LinearSimultaneousEvenDensity
import LinearPlaneHilbertOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear.SmoothLp
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [μ.Regular]

/-- Bounded operators agreeing on the actual smooth data agree almost
 everywhere on the intersection of their two Lp domains. -/
theorem even_Lp_operators_compatible (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))]
    (T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (Tp : Lp ℝ (2*n : ℕ) μ →L[ℝ] Lp ℝ (2*n : ℕ) μ)
    (hag : ∀ g : compactSmoothSubmodule X,
      (T2 (compactSmoothToLp μ 2 g):X→ℝ) =ᵐ[μ]
      (Tp (compactSmoothToLp μ (2*n : ℕ) g):X→ℝ))
    {f : X → ℝ} (hf2 : MemLp f 2 μ) (hfp : MemLp f (2*n : ℕ) μ) :
    (T2 (hf2.toLp f):X→ℝ) =ᵐ[μ] (Tp (hfp.toLp f):X→ℝ) := by
  obtain ⟨g,hg2,hgp⟩ := simultaneous_smooth_even_sequence μ n hn hf2 hfp
  have ht2 := tendstoInMeasure_of_tendsto_Lp (T2.continuous.continuousAt.tendsto.comp hg2)
  have htp := tendstoInMeasure_of_tendsto_Lp (Tp.continuous.continuousAt.tendsto.comp hgp)
  exact tendstoInMeasure_ae_unique ht2 (htp.congr (fun k => (hag (g k)).symm) Filter.EventuallyEq.rfl)

end RadialPower.ProjectedLinear.SmoothLp
namespace RadialPower.ProjectedLinear
open SmoothLp
local notation "P" => ℝ×ℝ
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual even-exponent slice Hilbert transforms are versions of the
 same operator, rather than unrelated bounded extensions. -/
theorem sliceHilbertLp_compatible_two (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))]
    {f : P → ℝ} (hf2 : MemLp f 2 μ) (hfp : MemLp f (2*n : ℕ) μ) :
    (sliceHilbertLp 1 (by omega) (hf2.toLp f):P→ℝ) =ᵐ[μ]
    (sliceHilbertLp n hn (hfp.toLp f):P→ℝ) := by
  apply even_Lp_operators_compatible μ n hn (sliceHilbertLp 1 (by omega))
    (sliceHilbertLp n hn) _ hf2 hfp
  intro g
  exact (sliceHilbertLp_coeFn 1 (by omega) g).trans (sliceHilbertLp_coeFn n hn g).symm

end RadialPower.ProjectedLinear
