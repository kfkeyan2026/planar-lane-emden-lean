import LinearHilbertEven
import LinearEvenMomentLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
namespace RadialPower.ProjectedLinear

theorem hilbertTransform_stronglyMeasurable {f : ℝ → ℝ} (hf : Continuous f) :
    StronglyMeasurable (hilbertTransform f) := by
  have hm : Measurable (fun p : ℝ × ℝ => (f (p.1+p.2)-f (p.1-p.2))/p.2) :=
    ((hf.measurable.comp (measurable_fst.add measurable_snd)).sub
      (hf.measurable.comp (measurable_fst.sub measurable_snd))).div measurable_snd
  have hi := hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))
  change StronglyMeasurable (fun x : ℝ => Real.pi⁻¹*
    ∫ t in Ioi (0 : ℝ), (f (x+t)-f (x-t))/t)
  exact stronglyMeasurable_const.mul hi

theorem hilbertTransform_add {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    hilbertTransform (f+g) = hilbertTransform f+hilbertTransform g := by
  funext x
  have he (t : ℝ) : ((f+g) (x+t)-(f+g) (x-t))/t =
      (f (x+t)-f (x-t))/t+(g (x+t)-g (x-t))/t := by simp only [Pi.add_apply]; ring
  change Real.pi⁻¹*(∫ t in Ioi (0 : ℝ), ((f+g) (x+t)-(f+g) (x-t))/t) = _
  simp_rw [he]
  rw [integral_add (symmetricHilbert_integrableOn hf hfc x)
    (symmetricHilbert_integrableOn hg hgc x)]
  change Real.pi⁻¹*(_+_) = Real.pi⁻¹*_+Real.pi⁻¹*_
  dsimp [symmetricHilbertIntegral]
  ring

theorem hilbertTransform_smul (c : ℝ) (f : ℝ → ℝ) :
    hilbertTransform (c • f) = c • hilbertTransform f := by
  funext x
  have he (t : ℝ) : ((c • f) (x+t)-(c • f) (x-t))/t =
      c*((f (x+t)-f (x-t))/t) := by simp only [Pi.smul_apply,smul_eq_mul]; ring
  change Real.pi⁻¹*(∫ t in Ioi (0 : ℝ), ((c • f) (x+t)-(c • f) (x-t))/t) = _
  simp_rw [he]
  rw [integral_const_mul]
  change Real.pi⁻¹*(c*_) = c*(Real.pi⁻¹*_)
  dsimp [symmetricHilbertIntegral]
  ring

/-- The actual compact C1 Hilbert transform belongs to L^(2n), with a
uniform standard norm estimate suitable for continuous linear extension. -/
theorem hilbertTransform_lpNorm_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      MemLp (hilbertTransform f) (2*n : ℕ) volume ∧
      lpNorm (hilbertTransform f) (2*n : ℕ) volume ≤ C*lpNorm f (2*n : ℕ) volume := by
  obtain ⟨C,hC,hCb⟩ := hilbertTransform_even_pow_uniform n hn
  refine ⟨C^((2*n : ℝ)⁻¹),Real.rpow_pos_of_pos hC _,?_⟩
  intro f hf hfc
  have hif : Integrable (fun x : ℝ => f x^(2*n)) :=
    (hf.continuous.pow _).integrable_of_hasCompactSupport
      (hfc.comp_left (g := fun a : ℝ => a^(2*n)) (by simp [show 2*n ≠ 0 by omega]))
  have hh := hCb f hf hfc
  have hbound := lpNorm_le_of_even_moment_bound n hn hf.continuous.aestronglyMeasurable
    (hilbertTransform_stronglyMeasurable hf.continuous).aestronglyMeasurable hif hh.1 hC.le hh.2
  exact ⟨hbound.2.1,hbound.2.2⟩

end RadialPower.ProjectedLinear
