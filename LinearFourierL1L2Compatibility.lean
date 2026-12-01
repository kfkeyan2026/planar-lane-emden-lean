import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

namespace RadialPower.ProjectedLinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem fourier_L2_coeFn_eq_of_integrable {f : V → ℂ}
    (hf1 : Integrable f (volume : Measure V)) (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume]
      (𝓕 f : V → ℂ) := by
  have hcontinuous : Continuous (𝓕 f : V → ℂ) := by
    simpa using!
      VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable (by norm_num))
    hcontinuous.locallyIntegrable
  intro g hgs hg
  have hgC : HasCompactSupport (Complex.ofRealCLM ∘ g) :=
    hg.comp_left rfl
  have hgsC : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by
    fun_prop
  let gs : 𝓢(V, ℂ) := hgC.toSchwartzMap hgsC
  have hdistribution :=
    congrArg (fun T : 𝓢'(V, ℂ) => T gs)
      (Lp.fourier_toTemperedDistribution_eq (hf2.toLp f))
  have hpair :
      (∫ x : V, gs x •
        (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure V)) x) =
      ∫ x : V, (𝓕 gs) x • (hf2.toLp f) x := by
    simpa only [TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply] using hdistribution.symm
  have hswap :
      (∫ x : V, (𝓕 gs) x • f x) =
      ∫ x : V, gs x • (𝓕 f) x := by
    simpa using!
      VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ V) Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ gs.integrable hf1
  have hcomplex :
      (∫ x : V, gs x •
        (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure V)) x) =
      ∫ x : V, gs x • (𝓕 f) x := by
    calc
      _ = ∫ x : V, (𝓕 gs) x • (hf2.toLp f) x := hpair
      _ = ∫ x : V, (𝓕 gs) x • f x := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := hswap
  simpa [gs, Function.comp_def] using hcomplex

theorem raw_fourier_memLp_two_of_integrable {f : V → ℂ}
    (hf1 : Integrable f (volume : Measure V)) (hf2 : MemLp f 2 volume) :
    MemLp (𝓕 f : V → ℂ) 2 (volume : Measure V) := by
  exact (memLp_congr_ae
    (fourier_L2_coeFn_eq_of_integrable hf1 hf2)).mp
      (Lp.memLp (𝓕 (hf2.toLp f)))

end RadialPower.ProjectedLinear
