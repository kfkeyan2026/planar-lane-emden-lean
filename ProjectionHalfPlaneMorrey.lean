import ProjectionSobolevReflectionVectorNorm
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem restricted_reflection_norm_toReal_le
    {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞} {F g : E → V}
    (hg : MemLp g p (volume.restrict UpperHalfPlane))
    (hb : eLpNorm F p volume ≤ 2 * eLpNorm g p (volume.restrict UpperHalfPlane))
    (S : Set E) :
    (eLpNorm F p (volume.restrict S)).toReal ≤
      2 * (eLpNorm g p (volume.restrict UpperHalfPlane)).toReal := by
  have hfinite : 2 * eLpNorm g p (volume.restrict UpperHalfPlane) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hg.eLpNorm_ne_top
  have hrestrict : eLpNorm F p (volume.restrict S) ≤ eLpNorm F p volume :=
    eLpNorm_mono_measure F Measure.restrict_le_self
  have hh := ENNReal.toReal_mono hfinite (hrestrict.trans hb)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hh

/-- Actual continuous representatives and uniform estimates on a ball meeting
the boundary, constructed from arbitrary nonzero-trace half-plane W1p data.
The pointwise estimates hold on the whole smaller ball, including its boundary
hyperplane; equality to the original datum is the appropriate a.e. statement. -/
theorem halfPlane_morrey_representative_uniform
    {p : ℝ} (hp : 2 < p) {x₀ : E} {R : ℝ} (hR : 0 < R) :
    ∃ CH CS : ℝ, 0 ≤ CH ∧ 0 ≤ CS ∧ ∀ {f : E → ℝ}
      (w : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) f UpperHalfPlane),
      ∃ v : E → ℝ, Continuous v ∧
        (v =ᵐ[volume.restrict (Metric.ball x₀ (R/4) ∩ UpperHalfPlane)] f) ∧
        (∀ x ∈ Metric.ball x₀ (R/4), ∀ y ∈ Metric.ball x₀ (R/4),
          ‖v x-v y‖ ≤ CH * dist x y ^ (1-2/p) *
            (eLpNorm w.weakGrad (ENNReal.ofReal p) (volume.restrict UpperHalfPlane)).toReal) ∧
        (∀ x ∈ Metric.ball x₀ (R/4), ‖v x‖ ≤ CS *
          ((eLpNorm f (ENNReal.ofReal p) (volume.restrict UpperHalfPlane)).toReal +
            (eLpNorm w.weakGrad (ENNReal.ofReal p) (volume.restrict UpperHalfPlane)).toReal)) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨CH,CS,hCH,hCS,hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.morrey_representative_of_W1pWitness_uniform
      (d := 2) hp (x₀ := x₀) hR
  refine ⟨2*CH,2*CS,by positivity,by positivity,?_⟩
  intro f w
  let W := evenReflectionWitness hp1 w
  let WB : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) (evenExtension f) (Metric.ball x₀ R) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball (subset_univ _) W
  obtain ⟨v,hv,hae,hpair,hsup⟩ := hbound WB
  have hvalue : (eLpNorm (evenExtension f) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R))).toReal ≤
      2*(eLpNorm f (ENNReal.ofReal p) (volume.restrict UpperHalfPlane)).toReal :=
    restricted_reflection_norm_toReal_le w.memLp
      (evenReflectionWitness_eLpNorm_bounds hp1 w).1 _
  have hgradient : (eLpNorm (fun x => ‖WB.weakGrad x‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R))).toReal ≤
      2*(eLpNorm w.weakGrad (ENNReal.ofReal p) (volume.restrict UpperHalfPlane)).toReal := by
    change (eLpNorm (fun x => ‖W.weakGrad x‖) _ _).toReal ≤ _
    rw [eLpNorm_norm]
    exact restricted_reflection_norm_toReal_le w.weakGrad_memLp
      (evenReflectionWitness_vector_eLpNorm_le hp1 w) _
  refine ⟨v,hv,?_,?_,?_⟩
  · have ha : v =ᵐ[volume.restrict (Metric.ball x₀ (R/4) ∩ UpperHalfPlane)] evenExtension f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hae
    filter_upwards [ha,ae_restrict_mem (Metric.isOpen_ball.measurableSet.inter upperHalfPlane_measurable)] with x hx hxs
    exact hx.trans (evenExtension_eqOn_upper f hxs.2)
  · intro x hx y hy
    have hb := hpair x hx y hy
    have hm := mul_le_mul_of_nonneg_left hgradient
      (mul_nonneg hCH (Real.rpow_nonneg (show 0 ≤ dist x y from dist_nonneg) (1-2/p)))
    exact hb.trans (hm.trans_eq (by ring))
  · intro x hx
    have hb := hsup x hx
    have hm := mul_le_mul_of_nonneg_left (add_le_add hvalue hgradient) hCS
    exact hb.trans (hm.trans_eq (by ring))

end RadialPower.ProjectionBoundaryRegularity
