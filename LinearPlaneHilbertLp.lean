import LinearPlaneSliceHilbert
import LinearHilbertLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear

theorem compactSupport_real_slice {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) (a : ℝ) :
    HasCompactSupport (fun t : ℝ => f (a,t)) := by
  have he : Topology.IsClosedEmbedding (fun t : ℝ => (a,t)) := by
    refine ⟨isEmbedding_prodMkRight a,?_⟩
    have hr : Set.range (fun t : ℝ => (a,t)) = {z : ℝ × ℝ | z.1 = a} := by
      ext z
      constructor
      · rintro ⟨t,rfl⟩; rfl
      · intro hz; exact ⟨z.2,Prod.ext hz.symm rfl⟩
    rw [hr]
    exact isClosed_eq continuous_fst continuous_const
  simpa only [Function.comp_def] using hf.comp_isClosedEmbedding he

theorem sliceHilbert_stronglyMeasurable {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    StronglyMeasurable (sliceHilbert f) := by
  have hp : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2+p.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd)
  have hn : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2-p.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd)
  have hm := (((hf.comp hp).measurable.sub (hf.comp hn).measurable).div
    measurable_snd).stronglyMeasurable
  have hi := hm.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  change StronglyMeasurable (fun z : ℝ × ℝ => Real.pi⁻¹*
    ∫ t in Ioi (0 : ℝ), (f (z.1,z.2+t)-f (z.1,z.2-t))/t)
  exact stronglyMeasurable_const.mul hi

theorem sliceHilbert_add {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    sliceHilbert (f+g) = sliceHilbert f+sliceHilbert g := by
  funext z
  exact congrFun (hilbertTransform_add (hf.comp (contDiff_const.prodMk contDiff_id))
    (compactSupport_real_slice hfc z.1) (hg.comp (contDiff_const.prodMk contDiff_id))
    (compactSupport_real_slice hgc z.1)) z.2

theorem sliceHilbert_smul (c : ℝ) (f : ℝ × ℝ → ℝ) :
    sliceHilbert (c • f) = c • sliceHilbert f := by
  funext z
  exact congrFun (hilbertTransform_smul c (fun t : ℝ => f (z.1,t))) z.2

/-- The actual slice Hilbert integral has a uniform standard Lp bound
on the plane at every even exponent. -/
theorem sliceHilbert_lpNorm_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      MemLp (sliceHilbert f) (2*n : ℕ) (volume.prod volume) ∧
      lpNorm (sliceHilbert f) (2*n : ℕ) (volume.prod volume) ≤
        C*lpNorm f (2*n : ℕ) (volume.prod volume) := by
  obtain ⟨C,hC,hCb⟩ := sliceHilbert_even_pow_uniform n hn
  refine ⟨C^((2*n : ℝ)⁻¹),Real.rpow_pos_of_pos hC _,?_⟩
  intro f hf hfc
  have hif : Integrable (fun z : ℝ × ℝ => f z^(2*n)) (volume.prod volume) :=
    (hf.continuous.pow _).integrable_of_hasCompactSupport
      (hfc.comp_left (g := fun a : ℝ => a^(2*n)) (by simp [show 2*n ≠ 0 by omega]))
  have hh := hCb f hf hfc
  have hbound := lpNorm_le_of_even_moment_bound n hn hf.continuous.aestronglyMeasurable
    (sliceHilbert_stronglyMeasurable hf.continuous).aestronglyMeasurable hif hh.1 hC.le hh.2
  exact ⟨hbound.2.1,hbound.2.2⟩

end RadialPower.ProjectedLinear
