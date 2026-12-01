import ProjectionPartialApproxSupport
import ProjectionWeakDifferenceEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Metric Filter Topology Set Function DeGiorgi
open scoped ENNReal Convolution Pointwise
namespace RadialPower.ProjectionBoundaryRegularity
open PartialApproxSupport
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def partialMollification (f : E → ℝ) (n : ℕ) : E → ℝ :=
  (shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem partialMollification_contDiff {f : E → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialMollification f n) :=
  (shrinkingBump (d := d) n).hasCompactSupport_normed.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (shrinkingBump (d := d) n).contDiff_normed
    (hf.locallyIntegrable (by norm_num))

theorem partialMollification_memLp {f : E → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (partialMollification f n) 2 volume := by
  refine ⟨(partialMollification_contDiff hf n).continuous.aestronglyMeasurable,?_⟩
  have hb := eLpNorm_normedConvolution_le (shrinkingBump (d := d) n)
    (p := 2) (by norm_num) (by simpa using hf)
  exact lt_of_le_of_lt (by simpa only [partialMollification,ENNReal.ofReal_ofNat] using hb) hf.eLpNorm_lt_top

/-- Smoothing commutes with a single actual weak partial derivative. No
other weak derivatives or support assumptions are imposed on f or g. -/
theorem partialMollification_fderiv {f g : E → ℝ} {i : Fin d}
    (hf : MemLp f 2 volume) (hd : HasWeakPartialDeriv i g f univ) (n : ℕ) (x : E) :
    fderiv ℝ (partialMollification f n) x (EuclideanSpace.single i 1) =
      partialMollification g n x := by
  let bump : E → ℝ := (shrinkingBump (d := d) n).normed volume
  let Dbump : E → E →L[ℝ] ℝ := fderiv ℝ bump
  let ei : E := EuclideanSpace.single i 1
  have hbump1 : ContDiff ℝ 1 bump := (shrinkingBump (d := d) n).contDiff_normed
  have hfd := (shrinkingBump (d := d) n).hasCompactSupport_normed.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hbump1 (hf.locallyIntegrable (by norm_num)) x
  have hDbump_cont : Continuous Dbump := hbump1.continuous_fderiv one_ne_zero
  have hDbump_compact : HasCompactSupport Dbump :=
    (shrinkingBump (d := d) n).hasCompactSupport_normed.fderiv (𝕜 := ℝ)
  have hfd' : fderiv ℝ (partialMollification f n) x ei =
      ((Dbump ⋆[ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ),volume] f) x) ei := by
    simpa [partialMollification,bump,Dbump,ei] using
      congrArg (fun A : E →L[ℝ] ℝ => A ei) hfd.fderiv
  have hconv_apply :
      ((Dbump ⋆[ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ),volume] f) x) ei =
        ((fun y => fderiv ℝ bump y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x := by
    calc
      _ = ((f ⋆[ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip,volume] Dbump) x) ei := by
        simpa [ContinuousLinearMap.precompL,Dbump] using
          congrArg (fun F => F x ei) (MeasureTheory.convolution_flip
            (L := ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) (f := f) (g := Dbump))
      _ = (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip,volume] (fun y => Dbump y ei)) x := by
        simpa [Dbump,bump] using MeasureTheory.convolution_precompR_apply
          (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (μ := volume) (f := f) (g := Dbump)
          (hf := hf.locallyIntegrable (by norm_num)) (hcg := hDbump_compact) (hg := hDbump_cont)
          (x₀ := x) (x := ei)
      _ = ((fun y => Dbump y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x := by
        simpa [smul_eq_mul,mul_comm] using congrArg (fun F => F x)
          ((MeasureTheory.convolution_flip (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) (f := f) (g := fun y => Dbump y ei)).symm)
  rw [hfd',hconv_apply]
  exact convolution_fderiv_eq_convolution_weakPartial_univ hd
    (shrinkingBump (d := d) n).contDiff_normed
    (shrinkingBump (d := d) n).hasCompactSupport_normed x

theorem partialMollification_tendsto {f : E → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm (fun x => partialMollification f n x-f x) 2 volume)
      atTop (𝓝 0) := by
  simpa only [partialMollification,ENNReal.ofReal_ofNat] using tendsto_eLpNorm_normedConvolution_sub
    (p := 2) (by norm_num) (by simpa using hf)

/-- Genuine simultaneous smooth L2 approximation of a function and just one
of its weak partial derivatives. The functions need not be compactly supported. -/
theorem exists_smooth_partial_L2_approx {f g : E → ℝ} {i : Fin d}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hd : HasWeakPartialDeriv i g f univ) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, MemLp (φ n) 2 volume) ∧
      (∀ n, MemLp (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) 2 volume) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x-f x) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-g x) 2 volume) atTop (𝓝 0) := by
  refine ⟨partialMollification f,partialMollification_contDiff hf,partialMollification_memLp hf,?_,
    partialMollification_tendsto hf,?_⟩
  · intro n
    simpa only [partialMollification_fderiv hf hd] using partialMollification_memLp hg n
  · simpa only [partialMollification_fderiv hf hd] using partialMollification_tendsto hg

end RadialPower.ProjectionBoundaryRegularity
