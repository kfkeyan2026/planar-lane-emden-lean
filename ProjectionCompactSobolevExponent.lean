import ProjectionHalfPlaneSubcritical
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section

namespace RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem compact_restrict_measure_ne_top
    {Ω K : Set E} (hK : IsCompact K) :
    (volume.restrict Ω) K ≠ ∞ := by
  exact ne_of_lt
    (lt_of_le_of_lt (Measure.restrict_apply_le Ω K) hK.measure_lt_top)

private theorem supported_memLp_decrease
    {μ : Measure E} {K : Set E} (hK : MeasurableSet K)
    (hfinite : μ K ≠ ∞) {p q : ℝ≥0∞} (hpq : p ≤ q)
    {g : E → ℝ} (hg : MemLp g q μ)
    (hsupport : g =ᵐ[μ] K.indicator g) :
    MemLp g p μ := by
  have hi : MemLp (K.indicator g) q μ := hg.indicator hK
  have hip : MemLp (K.indicator g) p μ :=
    hi.mono_exponent_of_measure_support_ne_top
      (fun x hx => indicator_of_notMem hx g) hfinite hpq
  refine ⟨hip.aestronglyMeasurable.congr hsupport.symm, ?_⟩
  rw [eLpNorm_congr_ae hsupport]
  exact hip.eLpNorm_lt_top

private theorem supported_eLpNorm_le
    {μ : Measure E} {K : Set E} (hK : MeasurableSet K)
    {p q : ℝ≥0∞} (hpq : p ≤ q)
    {g : E → ℝ} (hg : AEStronglyMeasurable g μ)
    (hsupport : g =ᵐ[μ] K.indicator g) :
    eLpNorm g p μ ≤
      eLpNorm g q μ * (μ K) ^ (1 / p.toReal - 1 / q.toReal) := by
  have hep :
      eLpNorm g p μ = eLpNorm g p (μ.restrict K) := by
    calc
      _ = eLpNorm (K.indicator g) p μ := eLpNorm_congr_ae hsupport
      _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hK
  calc
    eLpNorm g p μ = eLpNorm g p (μ.restrict K) := hep
    _ ≤ eLpNorm g q (μ.restrict K) *
        ((μ.restrict K) univ) ^ (1 / p.toReal - 1 / q.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hg.restrict
    _ ≤ eLpNorm g q μ *
        ((μ.restrict K) univ) ^ (1 / p.toReal - 1 / q.toReal) := by
      exact mul_le_mul_left
        (eLpNorm_mono_measure g
          (Measure.restrict_le_self : μ.restrict K ≤ μ)) _
    _ = _ := by simp

theorem compactSupport_weakGrad_ae_zero
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {f : E → ℝ} (hf : ∀ x, x ∉ K → f x = 0)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) (i : Fin 2) :
    (fun x => w.weakGrad x i) =ᵐ[volume.restrict (Ω ∩ Kᶜ)]
      (fun _ => (0 : ℝ)) := by
  have hU : IsOpen (Ω ∩ Kᶜ) := hΩ.inter hK.isClosed.isOpen_compl
  have hsub : Ω ∩ Kᶜ ⊆ Ω := inter_subset_left
  have hw :
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => w.weakGrad x i) f (Ω ∩ Kᶜ) :=
    (w.isWeakGrad i).restrict hU hsub
  have hz :
      DeGiorgi.HasWeakPartialDeriv i
        (fun _ => (0 : ℝ)) f (Ω ∩ Kᶜ) := by
    intro φ hφsmooth hφcompact hφsupport
    have hfzero :
        f =ᵐ[volume.restrict (Ω ∩ Kᶜ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact hf x hx.2
    have hleft :
        (∫ x in Ω ∩ Kᶜ,
          f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) = 0 := by
      calc
        _ = ∫ x in Ω ∩ Kᶜ, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hfzero] with x hx
          simp only [hx, zero_mul]
        _ = 0 := integral_zero _ _
    simpa only [zero_mul, integral_zero, neg_zero] using hleft
  have hgrad :
      MemLp (fun x => w.weakGrad x i) 2
        (volume.restrict (Ω ∩ Kᶜ)) := by
    simpa [Measure.restrict_restrict, hΩ.measurableSet,
      hK.isClosed.measurableSet.compl, inter_comm] using
      (w.weakGrad_component_memLp i).restrict Kᶜ
  have hzero :
      MemLp (fun _ : E => (0 : ℝ)) 2
        (volume.restrict (Ω ∩ Kᶜ)) := MemLp.zero
  exact hw.ae_eq hU hz
    (hgrad.locallyIntegrable (by norm_num))
    (hzero.locallyIntegrable (by norm_num))

theorem compactSupport_weakGrad_ae_indicator
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {f : E → ℝ} (hf : ∀ x, x ∉ K → f x = 0)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) (i : Fin 2) :
    (fun x => w.weakGrad x i) =ᵐ[volume.restrict Ω]
      K.indicator (fun x => w.weakGrad x i) := by
  have hz := compactSupport_weakGrad_ae_zero hΩ hK hf w i
  have hz' :
      ∀ᵐ x ∂volume, x ∈ Ω ∩ Kᶜ → w.weakGrad x i = 0 :=
    (ae_restrict_iff' (hΩ.inter hK.isClosed.isOpen_compl).measurableSet).mp hz
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [hz'] with x hx hxΩ
  by_cases hxK : x ∈ K
  · simp only [indicator_of_mem hxK]
  · rw [indicator_of_notMem hxK]
    exact hx ⟨hxΩ, hxK⟩

def compactSupport_lowerExponentWitness
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ} (hf : ∀ x, x ∉ K → f x = 0)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    DeGiorgi.MemW1pWitness (ENNReal.ofReal p) f Ω := by
  have _hp_pos : 0 < p := lt_trans (by norm_num) hp
  have hpq : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂.le
  have hfinite := compact_restrict_measure_ne_top (Ω := Ω) hK
  refine
    { memLp := w.memLp.mono_exponent_of_measure_support_ne_top hf hfinite hpq
      weakGrad := w.weakGrad
      weakGrad_component_memLp := ?_
      isWeakGrad := w.isWeakGrad }
  intro i
  exact supported_memLp_decrease hK.isClosed.measurableSet hfinite hpq
    (w.weakGrad_component_memLp i)
    (compactSupport_weakGrad_ae_indicator hΩ hK hf w i)

@[simp]
theorem compactSupport_lowerExponentWitness_weakGrad
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ} (hf : ∀ x, x ∉ K → f x = 0)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    (compactSupport_lowerExponentWitness hΩ hK hp hp₂ hf w).weakGrad =
      w.weakGrad := rfl

theorem compactSupport_lowerExponent_eLpNorm_bounds
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ} (hf : ∀ x, x ∉ K → f x = 0)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    (volume.restrict Ω) K ≠ ∞ ∧
      eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ≤
        eLpNorm f 2 (volume.restrict Ω) *
          ((volume.restrict Ω) K) ^ (1 / p - 1 / 2 : ℝ) ∧
      ∀ i : Fin 2,
        eLpNorm (fun x => w.weakGrad x i) (ENNReal.ofReal p)
            (volume.restrict Ω) ≤
          eLpNorm (fun x => w.weakGrad x i) 2
              (volume.restrict Ω) *
            ((volume.restrict Ω) K) ^ (1 / p - 1 / 2 : ℝ) := by
  have hpq : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂.le
  have hpnonneg : 0 ≤ p := le_trans (by norm_num) hp.le
  have hfi : f =ᵐ[volume.restrict Ω] K.indicator f := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, hf x hx]
  refine ⟨compact_restrict_measure_ne_top hK, ?_, ?_⟩
  · simpa [ENNReal.toReal_ofReal hpnonneg] using
      supported_eLpNorm_le hK.isClosed.measurableSet hpq
        w.memLp.aestronglyMeasurable hfi
  · intro i
    simpa [ENNReal.toReal_ofReal hpnonneg] using
      supported_eLpNorm_le hK.isClosed.measurableSet hpq
        (w.weakGrad_component_memLp i).aestronglyMeasurable
        (compactSupport_weakGrad_ae_indicator hΩ hK hf w i)

def hasCompactSupport_lowerExponentWitness
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ} (hf : HasCompactSupport f)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    DeGiorgi.MemW1pWitness (ENNReal.ofReal p) f Ω :=
  compactSupport_lowerExponentWitness hΩ hf hp hp₂
    (fun x hx => by
      by_contra hfx
      exact hx (subset_closure hfx)) w

@[simp]
theorem hasCompactSupport_lowerExponentWitness_weakGrad
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ} (hf : HasCompactSupport f)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    (hasCompactSupport_lowerExponentWitness hΩ hp hp₂ hf w).weakGrad =
      w.weakGrad := rfl

theorem halfPlane_compactSupport_W12_subcritical_memLp
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ} (hf : HasCompactSupport f)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane) :
    MemLp f (ENNReal.ofReal (2 * p / (2 - p)))
      (volume.restrict UpperHalfPlane) := by
  have hΩ : IsOpen UpperHalfPlane := by
    change IsOpen {x : E | 0 < x 1}
    exact isOpen_lt continuous_const (by fun_prop)
  exact halfPlane_subcritical_memLp hp hp₂
    (hasCompactSupport_lowerExponentWitness hΩ hp hp₂ hf w) hf

end RadialPower.ProjectionBoundaryRegularity
