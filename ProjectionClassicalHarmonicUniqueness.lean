import ProjectionClassicalPointwisePoisson
import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Classical uniqueness on the actual closed domain follows from the
maximum principle. No Sobolev membership of the competing function is assumed. -/
theorem harmonic_unique_on_closure {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {u v : V → ℝ}
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (huH : HarmonicOnNhd u Ω) (hvH : HarmonicOnNhd v Ω)
    (hb : EqOn u v (frontier Ω)) : EqOn u v (closure Ω) := by
  have hD : HarmonicOnNhd (u-v) Ω := fun x hx => (huH x hx).sub (hvH x hx)
  have hc : ContinuousOn (u-v) (closure Ω) := hu.sub hv
  have hz : ∀ x ∈ Ω, Laplacian.laplacian (u-v) x=0 :=
    fun x hx => (hD x hx).2.eq_of_nhds
  have hle := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hΩb.isCompact_closure hc.upperSemicontinuousOn
    (fun x hx => (hD x (hΩ.interior_eq ▸ hx)).1)
    (fun x hx => le_of_eq (hz x (hΩ.interior_eq ▸ hx)).symm)
    (C := 0) (fun x hx => le_of_eq (sub_eq_zero.mpr (hb hx)))
  have hne := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hΩb.isCompact_closure hc.neg.upperSemicontinuousOn
    (fun x hx => (hD x (hΩ.interior_eq ▸ hx)).1.neg)
    (C := 0) (by
      intro x hx
      rw [laplacian_neg,Pi.neg_apply,hz x (hΩ.interior_eq ▸ hx)]
      norm_num)
    (fun x hx => by simp only [Pi.neg_apply,Pi.sub_apply,hb hx,sub_self,neg_zero,le_refl])
  intro x hx
  have h1 := hle x hx
  have h2 := hne x hx
  change u x-v x≤0 at h1
  change -(u x-v x)≤0 at h2
  linarith

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
