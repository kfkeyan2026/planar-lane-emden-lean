import ProjectionSmoothDifferenceEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem eLpNorm_eq_restrict_of_tsupport_subset {Ω : Set E} (hΩ : MeasurableSet Ω)
    {f : E → ℝ} (hf : tsupport f ⊆ Ω) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict Ω) := by
  have heq : Ω.indicator f = f := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx f,
        DeGiorgi.zero_outside_of_tsupport_subset hf hx]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ, heq]

omit [NeZero d] in
theorem smooth_difference_energy_restrict {Ω : Set E} (hΩ : MeasurableSet Ω)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfs : tsupport f ⊆ Ω)
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (differenceQuotient i h f) 2 (volume.restrict Ω) ≤
      eLpNorm (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) 2
        (volume.restrict Ω) := by
  calc
    _ ≤ eLpNorm (differenceQuotient i h f) 2 volume := eLpNorm_restrict_le _ _ _ _
    _ ≤ eLpNorm (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) 2 volume :=
      eLpNorm_differenceQuotient_le_eLpNorm_partialDeriv hf i hh
    _ = _ := eLpNorm_eq_restrict_of_tsupport_subset hΩ
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hfs) 2

omit [NeZero d] in
theorem eLpNorm_tendsto_of_l2_approx {μ : Measure E} {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr hlim
  simpa only [Function.comp_def, Lp.enorm_toLp] using (continuous_enorm.tendsto (hg.toLp g)).comp h

omit [NeZero d] in
theorem memLp_differenceQuotient {Ω : Set E} (i : Fin d) (h : ℝ)
    (hΩv : ∀ x : E, x + h • EuclideanSpace.single i 1 ∈ Ω ↔ x ∈ Ω)
    {f : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (differenceQuotient i h f) 2 (volume.restrict Ω) := by
  have ht := hf.comp_measurePreserving (translation_preserves_restricted_volume hΩv)
  have heq : differenceQuotient i h f =
      h⁻¹ • ((f ∘ fun x => x + h • EuclideanSpace.single i 1) - f) := by
    funext x
    simp only [differenceQuotient, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Function.comp_apply, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (ht.sub hf).const_smul h⁻¹

omit [NeZero d] in
theorem differenceQuotient_l2_approx {Ω : Set E} (i : Fin d) (h : ℝ)
    (hΩv : ∀ x : E, x + h • EuclideanSpace.single i 1 ∈ Ω ↔ x ∈ Ω)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 (volume.restrict Ω))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => differenceQuotient i h (f n) x - differenceQuotient i h g x)
        2 (volume.restrict Ω)) atTop (𝓝 0) := by
  have hm := translation_preserves_restricted_volume hΩv
  have hbound (n : ℕ) : eLpNorm
      (fun x => differenceQuotient i h (f n) x - differenceQuotient i h g x)
        2 (volume.restrict Ω) ≤
      ‖h⁻¹‖ₑ * (eLpNorm (fun x => f n x - g x) 2 (volume.restrict Ω) +
        eLpNorm (fun x => f n x - g x) 2 (volume.restrict Ω)) := by
    let e : E → ℝ := fun x => f n x - g x
    have he : MemLp e 2 (volume.restrict Ω) := (hf n).sub hg
    have ht := he.comp_measurePreserving hm
    have heq : (fun x => differenceQuotient i h (f n) x - differenceQuotient i h g x) =
        h⁻¹ • (fun x => e (x + h • EuclideanSpace.single i 1) - e x) := by
      funext x
      simp only [differenceQuotient, e, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [heq, eLpNorm_const_smul]
    gcongr
    have hsub := eLpNorm_sub_le ht.aestronglyMeasurable he.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hn : eLpNorm (e ∘ fun x : E => x + h • EuclideanSpace.single i 1)
        2 (volume.restrict Ω) = eLpNorm e 2 (volume.restrict Ω) :=
      eLpNorm_comp_measurePreserving (f := fun x : E => x + h • EuclideanSpace.single i 1)
        (g := e) (p := 2) he.aestronglyMeasurable hm
    rw [hn] at hsub
    convert! hsub using 1
  have hz : Tendsto (fun n => ‖h⁻¹‖ₑ *
      (eLpNorm (fun x => f n x - g x) 2 (volume.restrict Ω) +
        eLpNorm (fun x => f n x - g x) 2 (volume.restrict Ω))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (ENNReal.Tendsto.const_mul (a := ‖h⁻¹‖ₑ) (hlim.add hlim) (Or.inr ENNReal.coe_ne_top))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => bot_le) hbound

omit [NeZero d] in
/-- The uniform L2 difference-quotient bound is derived from actual H01
approximation, FTC and Jensen. It is not a regularity hypothesis. -/
theorem memH01_difference_energy {Ω : Set E} (hΩ : IsOpen Ω)
    (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (hΩv : ∀ x : E, x + h • EuclideanSpace.single i 1 ∈ Ω ↔ x ∈ Ω)
    {f : E → ℝ} (hf : DeGiorgi.MemH01 f Ω)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    eLpNorm (differenceQuotient i h f) 2 (volume.restrict Ω) ≤
      eLpNorm (fun x => w.weakGrad x i) 2 (volume.restrict Ω) := by
  obtain ⟨_, w₀, φ, hφ, hφc, hφs, hlim, hgradlim⟩ := hf
  have hφLp (n : ℕ) : MemLp (φ n) 2 (volume.restrict Ω) :=
    ((hφ n).continuous.memLp_of_hasCompactSupport (hφc n)).restrict Ω
  have hgradLp (n : ℕ) : MemLp
      (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) :=
    (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      ((hφc n).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))).restrict Ω
  have hq := eLpNorm_tendsto_of_l2_approx
    (fun n => memLp_differenceQuotient i h hΩv (hφLp n))
    (memLp_differenceQuotient i h hΩv w₀.memLp)
    (differenceQuotient_l2_approx i h hΩv hφLp w₀.memLp hlim)
  have hg := eLpNorm_tendsto_of_l2_approx hgradLp (w₀.weakGrad_component_memLp i) (hgradlim i)
  have hb := le_of_tendsto_of_tendsto hq hg (Filter.Eventually.of_forall fun n =>
    smooth_difference_energy_restrict hΩ.measurableSet ((hφ n).of_le (by simp)) (hφs n) i hh)
  have heq := DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (w₀.isWeakGrad i) (w.isWeakGrad i)
    ((w₀.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  exact hb.trans_eq (eLpNorm_congr_ae heq)

/-- A common bound for every nonzero tangential step on the half-plane. -/
theorem halfPlane_tangential_difference_energy
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : DeGiorgi.MemH01 f UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (differenceQuotient 0 h f) 2 (volume.restrict UpperHalfPlane) ≤
      eLpNorm (fun x => w.weakGrad x 0) 2 (volume.restrict UpperHalfPlane) := by
  apply memH01_difference_energy (i := 0) _ hh _ hf w
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro x
    simp [UpperHalfPlane]

end RadialPower.ProjectionBoundaryRegularity
