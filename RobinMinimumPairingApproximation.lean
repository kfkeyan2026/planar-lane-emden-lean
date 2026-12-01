import RobinMinimumCutoffApproximation
import RobinMinimumTransportPairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem linftyInclusion_continuous {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Continuous (linftyInclusion μ r) := by
  have hb : ∀f : Lp ℝ ∞ μ,‖linftyInclusion μ r f‖≤
      ((measureUnivNNReal μ : ℝ)^r.toReal⁻¹)*‖f‖ := by
    intro f
    apply Lp.norm_le_of_ae_bound (norm_nonneg f)
    filter_upwards [linftyInclusion_coeFn μ r f,
      RadialPower.SignedGreen.memLp_top_ae_abs_bound (Lp.memLp f)] with x hx hb
    rw [hx,Real.norm_eq_abs]
    simpa only [Lp.norm_def] using hb
  exact ((linftyInclusion μ r).mkContinuous _ hb).continuous

/-- The real complete-Lp Green pairing is continuous along bounded-source
approximants in their actual L-infinity norm. -/
theorem green_pairing_tendsto_of_top_tendsto
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)]
    (r s t : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate s t]
    (F G : ℕ→Lp ℝ ∞ (volume.restrict Ω))
    (f g : Lp ℝ ∞ (volume.restrict Ω))
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n=>∫x in Ω,
      greenLpOperator hΩ hb hg r s (linftyInclusion (volume.restrict Ω) r (F n)) x*
      linftyInclusion (volume.restrict Ω) t (G n) x)
      atTop (𝓝 (∫x in Ω,
        greenLpOperator hΩ hb hg r s (linftyInclusion (volume.restrict Ω) r f) x*
        linftyInclusion (volume.restrict Ω) t g x)) := by
  let T := greenLpOperator hΩ hb hg r s
  let B := realLpPairing (volume.restrict Ω) s t
  have hFr := ((linftyInclusion_continuous (volume.restrict Ω) r).tendsto f).comp hF
  have hGt := ((linftyInclusion_continuous (volume.restrict Ω) t).tendsto g).comp hG
  have hTF := (T.continuous.tendsto _).comp hFr
  have hc : Continuous (fun z : Lp ℝ s (volume.restrict Ω) × Lp ℝ t (volume.restrict Ω) =>
      B z.1 z.2) := (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have hh := (hc.tendsto _).comp (hTF.prodMk_nhds hGt)
  simpa only [B,T,realLpPairing_apply,Function.comp_def] using hh

/-- The same approximation remains valid after the actual area transport;
the transport acts by an isometry on each complete L-infinity space. -/
theorem transport_top_tendsto {Ω : Set Plane} {a b : Plane}
    (Φ : AreaTransport Ω a b) (F : ℕ→Lp ℝ ∞ (volume.restrict Ω))
    (f : Lp ℝ ∞ (volume.restrict Ω)) (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun n=>Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain (F n))
      atTop (𝓝 (Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain f)) :=
  ((Lp.isometry_compMeasurePreserving Φ.inverse_preserves_domain).continuous.tendsto f).comp hF

end PlanarPDE.RobinMinimum
