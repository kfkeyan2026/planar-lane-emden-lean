import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace RadialPower.ProjectionBoundaryRegularity

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- Restricting volume to a translation-invariant domain preserves the actual
translation measure, including domains of infinite measure. -/
theorem translation_preserves_restricted_volume {Ω : Set E} {v : E}
    (hΩv : ∀ x : E, x + v ∈ Ω ↔ x ∈ Ω) :
    MeasurePreserving (fun x : E => x + v) (volume.restrict Ω) (volume.restrict Ω) := by
  have heq : (fun x : E => x + v) ⁻¹' Ω = Ω := Set.ext hΩv
  simpa only [heq] using
    (measurePreserving_add_right (volume : Measure E) v).restrict_preimage_emb
      (Homeomorph.addRight v).measurableEmbedding Ω

omit [NeZero d] in
theorem translation_tsupport_subset {Ω : Set E} {v : E}
    (hΩv : ∀ x : E, x + v ∈ Ω ↔ x ∈ Ω)
    {f : E → ℝ} (hf : tsupport f ⊆ Ω) :
    tsupport (fun x : E => f (x + v)) ⊆ Ω := by
  rw [show (fun x : E => f (x + v)) = f ∘ Homeomorph.addRight v from rfl,
    tsupport_comp_eq_preimage]
  intro x hx
  exact (hΩv x).mp (hf hx)

omit [NeZero d] in
/-- Weak partial derivatives commute with translations that preserve the
domain, proved by translating the compactly supported test function. -/
theorem weakPartialDeriv_translate {Ω : Set E} {v : E}
    (hΩv : ∀ x : E, x + v ∈ Ω ↔ x ∈ Ω)
    {i : Fin d} {f g : E → ℝ}
    (hf : DeGiorgi.HasWeakPartialDeriv i g f Ω) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => g (x + v))
      (fun x => f (x + v)) Ω := by
  have hΩneg : ∀ x : E, x + -v ∈ Ω ↔ x ∈ Ω := by
    intro x
    simpa only [neg_add_cancel_right] using (hΩv (x + -v)).symm
  intro φ hφ hφc hφs
  let ψ : E → ℝ := fun x => φ (x + -v)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.addRight (-v))
  have hψs : tsupport ψ ⊆ Ω := translation_tsupport_subset hΩneg hφs
  have ht := hf ψ hψ hψc hψs
  have hm := translation_preserves_restricted_volume hΩv
  have hleft := hm.integral_comp (Homeomorph.addRight v).measurableEmbedding
    (fun x => f x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
  have hright := hm.integral_comp (Homeomorph.addRight v).measurableEmbedding
    (fun x => g x * ψ x)
  simpa only [ψ, fderiv_comp_add_right, add_neg_cancel_right] using
    hleft.trans (ht.trans (congrArg Neg.neg hright.symm))

/-- The translated weak gradient is an explicit Sobolev witness. -/
def translatedWitness {p : ℝ≥0∞} {Ω : Set E} {v : E}
    (hΩv : ∀ x : E, x + v ∈ Ω ↔ x ∈ Ω)
    {f : E → ℝ} (w : DeGiorgi.MemW1pWitness p f Ω) :
    DeGiorgi.MemW1pWitness p (fun x => f (x + v)) Ω where
  memLp := w.memLp.comp_measurePreserving (translation_preserves_restricted_volume hΩv)
  weakGrad := fun x => w.weakGrad (x + v)
  weakGrad_component_memLp i := (w.weakGrad_component_memLp i).comp_measurePreserving
    (translation_preserves_restricted_volume hΩv)
  isWeakGrad i := weakPartialDeriv_translate hΩv (w.isWeakGrad i)

omit [NeZero d] in
/-- Genuine zero-boundary Sobolev membership is preserved by a domain-
preserving translation: both the function and gradient approximations are
translated, with exactly unchanged error norms. -/
theorem memW01p_translate {p : ℝ≥0∞} {Ω : Set E} {v : E}
    (hΩv : ∀ x : E, x + v ∈ Ω ↔ x ∈ Ω)
    {f : E → ℝ} (hf : DeGiorgi.MemW01p p f Ω) :
    DeGiorgi.MemW01p p (fun x => f (x + v)) Ω := by
  obtain ⟨_, w, φ, hφ, hφc, hφs, hlim, hgradlim⟩ := hf
  let wt := translatedWitness hΩv w
  refine ⟨wt.memW1p, wt, (fun n x => φ n (x + v)), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hφ n).comp (contDiff_id.add contDiff_const)
  · intro n
    exact (hφc n).comp_homeomorph (Homeomorph.addRight v)
  · intro n
    exact translation_tsupport_subset hΩv (hφs n)
  · have heq (n : ℕ) :
        eLpNorm (fun x => φ n (x + v) - f (x + v)) p (volume.restrict Ω) =
          eLpNorm (fun x => φ n x - f x) p (volume.restrict Ω) :=
        eLpNorm_comp_measurePreserving (f := fun x : E => x + v)
          (g := fun x : E => φ n x - f x) (p := p)
          ((hφ n).continuous.aestronglyMeasurable.sub w.memLp.aestronglyMeasurable)
          (translation_preserves_restricted_volume hΩv)
    simp_rw [heq]
    exact hlim
  · intro i
    change Tendsto (fun n => eLpNorm
      (fun x => (fderiv ℝ (fun y => φ n (y + v)) x) (EuclideanSpace.single i 1) -
        w.weakGrad (x + v) i) p (volume.restrict Ω)) atTop (nhds 0)
    simp only [fderiv_comp_add_right]
    have heq (n : ℕ) :
        eLpNorm (fun x => (fderiv ℝ (φ n) (x + v)) (EuclideanSpace.single i 1) -
          w.weakGrad (x + v) i) p (volume.restrict Ω) =
        eLpNorm (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
          w.weakGrad x i) p (volume.restrict Ω) :=
      eLpNorm_comp_measurePreserving (f := fun x : E => x + v)
        (g := fun x : E => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - w.weakGrad x i)
        (p := p)
        (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const |>.aestronglyMeasurable.sub
          (w.weakGrad_component_memLp i).aestronglyMeasurable)
        (translation_preserves_restricted_volume hΩv)
    simp_rw [heq]
    exact hgradlim i

/-- The actual difference quotient is zero-boundary Sobolev, with no
assumption on uniform bounds and including the totalized value at h=0. -/
theorem memW01p_difference_quotient {Ω : Set E} {v : E}
    (hΩv : ∀ x : E, x + v ∈ Ω ↔ x ∈ Ω)
    {f : E → ℝ} (hf : DeGiorgi.MemW01p 2 f Ω) (h : ℝ) :
    DeGiorgi.MemW01p 2 (fun x => (f (x + v) - f x) / h) Ω := by
  simpa only [div_eq_mul_inv, mul_comm] using ((memW01p_translate hΩv hf).sub hf).smul h⁻¹

abbrev UpperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}

/-- Tangential differences preserve the actual H01 approximation condition
on the half-plane; the normal coordinate is unchanged exactly. -/
theorem halfPlane_tangential_difference_memH01
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : DeGiorgi.MemH01 f UpperHalfPlane) (h : ℝ) :
    DeGiorgi.MemH01
      (fun x => (f (x + h • EuclideanSpace.single 0 1) - f x) / h) UpperHalfPlane := by
  apply memW01p_difference_quotient (f := f) (h := h) _ hf
  intro x
  simp [UpperHalfPlane]

end RadialPower.ProjectionBoundaryRegularity
