import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RadialPower.SignedGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A bounded measurable multiplier acts on a genuine L1 function. -/
theorem bounded_smul_integrable_and_norm {k : E → H} (hk : Integrable k)
    {g : E → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ}
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) :
    Integrable (fun y => g y • k y) ∧
      ‖∫ y, g y • k y‖ ≤ M * ∫ y, ‖k y‖ := by
  have hi : Integrable (fun y => g y • k y) :=
    hk.bdd_smul M hg (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
  calc
    (∫ y, ‖g y • k y‖) ≤ ∫ y, M * ‖k y‖ := by
      apply integral_mono_ae hi.norm (hk.norm.const_mul M)
      filter_upwards [hb] with y hy
      simpa only [norm_smul,Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right hy (norm_nonneg (k y))
    _ = M * ∫ y, ‖k y‖ := integral_const_mul _ _

/-- Integration against an a.e. bounded measurable scalar is continuous on L1. -/
theorem continuous_bounded_L1_pairing {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) :
    Continuous (fun k : Lp H 1 (volume : Measure E) => ∫ y, g y • k y) := by
  have hLip : LipschitzWith ⟨M,hM⟩
      (fun k : Lp H 1 (volume : Measure E) => ∫ y, g y • k y) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have ha : Integrable (a : E → H) := memLp_one_iff_integrable.mp (Lp.memLp a)
    have hb' : Integrable (b : E → H) := memLp_one_iff_integrable.mp (Lp.memLp b)
    have hga := (bounded_smul_integrable_and_norm ha hg hb).1
    have hgb := (bounded_smul_integrable_and_norm hb' hg hb).1
    have hd := (bounded_smul_integrable_and_norm (ha.sub hb') hg hb).2
    have hnorm : (∫ y, ‖a y-b y‖) = ‖a-b‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae ((Lp.coeFn_sub a b).fun_comp norm).symm
    rw [dist_eq_norm,dist_eq_norm,← integral_sub hga hgb]
    simp only [← smul_sub] at *
    exact hd.trans_eq (congrArg (fun t : ℝ => M*t) hnorm)
  exact hLip.continuous

/-- L1 kernels convolved with bounded measurable scalar data are continuous.
No continuity assumption on the data is used. -/
theorem bounded_convolution_continuous {k : E → H} (hk : Integrable k)
    {g : E → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) :
    Continuous (fun x : E => ∫ y, g y • k (x-y)) := by
  let K : Lp H 1 (volume : Measure E) := hk.toL1 k
  let T : E → C(E,E) := fun x => ⟨fun y => x-y,continuous_const.sub continuous_id⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.sub continuous_snd
  have hMP (x : E) : MeasurePreserving (T x) volume volume :=
    volume.measurePreserving_sub_left x
  have hC : Continuous (fun x => Lp.compMeasurePreserving (T x) (hMP x) K) :=
    continuous_const.compMeasurePreservingLp hT hMP (by norm_num)
  have hp := (continuous_bounded_L1_pairing (H:=H) hg hM hb).comp hC
  apply hp.congr
  intro x
  apply integral_congr_ae
  have he : (fun y => (Lp.compMeasurePreserving (T x) (hMP x) K) y) =ᵐ[volume]
      fun y => k (x-y) := by
    refine (Lp.coeFn_compMeasurePreserving K (hMP x)).trans ?_
    exact (hMP x).quasiMeasurePreserving.ae hk.coeFn_toL1
  filter_upwards [he] with y hy
  rw [hy]

/-- The same literal convolution exists at every point and has the uniform
L-infinity bound supplied by the actual L1 norm of its kernel. -/
theorem bounded_convolution_uniform_bound {k : E → H} (hk : Integrable k)
    {g : E → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ}
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) (x : E) :
    Integrable (fun y => g y • k (x-y)) ∧
      ‖∫ y, g y • k (x-y)‖ ≤ M * ∫ y, ‖k y‖ := by
  have hi : Integrable (fun y => k (x-y)) :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hk
  obtain ⟨hI,hB⟩ := bounded_smul_integrable_and_norm hi hg hb
  refine ⟨hI,?_⟩
  simpa only [integral_sub_left_eq_self (fun y => ‖k y‖) volume x] using hB

end RadialPower.SignedGreen
