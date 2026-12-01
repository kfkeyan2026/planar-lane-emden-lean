import SharpNewtonHarmonicRemainder
import Mathlib.Analysis.Complex.Harmonic.Analytic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis
open ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem plane_harmonic_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : HarmonicOnNhd u Ω) (n : ℕ∞ω) :
    ContDiffOn ℝ n u Ω := by
  intro x hx
  have hh := hu x (mem_of_mem_nhds (hΩ.mem_nhds hx))
  have hz : HarmonicAt (fun z : ℂ => u (planeComplex.symm z))
      (planeComplex x) := by
    refine ⟨?_, ?_⟩
    · have hhc : ContDiffAt ℝ 2 u (planeComplex.symm (planeComplex x)) := by
        simpa only [planeComplex.symm_apply_apply] using hh.1
      exact hhc.comp (planeComplex x)
        planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    · have he : ∀ᶠ y in 𝓝 x, Laplacian.laplacian u y = 0 := hh.2
      have ht :
          Tendsto planeComplex.symm (𝓝 (planeComplex x)) (𝓝 x) := by
        simpa only [planeComplex.symm_apply_apply] using
          (planeComplex.symm.continuous.continuousAt
            (x := planeComplex x)).tendsto
      filter_upwards [ht.eventually he] with z hz
      exact (planeComplex.symm.laplacian_comp u z).trans hz
  have hc := (HarmonicAt.analyticAt hz).contDiffAt (n := n)
  have hb := hc.comp x
    planeComplex.toContinuousLinearEquiv.contDiff.contDiffAt
  have huAt : ContDiffAt ℝ n u x := by
    simpa only [Function.comp_def, planeComplex.symm_apply_apply] using hb
  exact huAt.contDiffWithinAt

end RadialPower.SharpSchauder
